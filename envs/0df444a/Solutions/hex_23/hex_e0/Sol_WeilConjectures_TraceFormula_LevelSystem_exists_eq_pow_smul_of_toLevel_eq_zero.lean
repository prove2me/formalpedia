-- Prove2me | solution 1 for WeilConjectures.TraceFormula.LevelSystem.exists_eq_pow_smul_of_toLevel_eq_zero
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-11-26T05:40:51.799803+00:00
-- url     : https://prove2.me/submissions/e0584a27-7a3a-4ff3-a261-aa9b6cebe762

import Mathlib
import Definitions.hex_14.hex_04.Def_WeilConjectures_TraceFormula_LevelSystem
import Definitions.hex_f2.hex_78.Def_WeilConjectures_TraceFormula_MatrixComplex
import Definitions.hex_af.hex_02.Def_WeilConjectures_projectiveSpace
import Definitions.hex_59.hex_68.Def_WeilConjectures_zetaFunction

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.TraceFormula.LevelSystem.exists_eq_pow_smul_of_toLevel_eq_zero`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

noncomputable section

namespace WeilConjectures.TraceFormula

open Matrix

universe u v

namespace MatCx

variable {R : Type u} [CommRing R] {r : ℕ → ℕ} (C : MatCx R r)

lemma bd_le_cyc : ∀ i, C.bd i ≤ C.cyc i
  | 0 => bot_le
  | i + 1 => by
    rintro _ ⟨y, rfl⟩
    change C.d (i + 1) *ᵥ (C.d i *ᵥ y) = 0
    rw [Matrix.mulVec_mulVec, C.d_d, Matrix.zero_mulVec]

variable {C}

variable {S : Type v} [CommRing S] (f : R →+* S)

lemma vmap_apply {n : ℕ} (v : Fin n → R) : vmap f n v = f ∘ v := rfl

variable {f} {C' : MatCx S r}

end MatCx

end WeilConjectures.TraceFormula
end

end

section

noncomputable section

open CategoryTheory AlgebraicGeometry TensorProduct

namespace WeilConjectures.PoincareDuality

open WeilConjectures.TraceFormula

variable (ℓ : ℕ) [Fact ℓ.Prime]

namespace Padic

lemma ellZ_ne_zero : (ℓ : ℤ_[ℓ]) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : ℓ.Prime).ne_zero

variable {ℓ}

open Matrix in

/-- For a strict $\ell$-adic system of matrix complexes with limit $C$: $\ker\big(H^i(C)\to H^i(C_\nu)\big)\subseteq\ell^{\nu+1}H^i(C)$ -/
theorem _root_.solution {r : ℕ → ℕ} (S : LevelSystem ℓ r) (ν i : ℕ) (h : S.Cz.H i)
    (hh : S.toLevel ν i h = 0) : ∃ w, h = ((ℓ : ℤ_[ℓ]) ^ (ν + 1)) • w := by
  obtain ⟨⟨z, hz⟩, rfl⟩ := S.Cz.cls_surjective i h
  have hb : MatCx.vmap (PadicInt.toZModPow (p := ℓ) (ν + 1)) _ z ∈ (S.C ν).bd i :=
    ((S.C ν).cls_eq_zero_iff (MatCx.cycMap (S.Cz_map ν) i ⟨z, hz⟩)).mp hh
  obtain ⟨b, hbB, hb0⟩ : ∃ b ∈ S.Cz.bd i,
      MatCx.vmap (PadicInt.toZModPow (p := ℓ) (ν + 1)) _ (z - b) = 0 := by
    cases i with
    | zero =>
      refine ⟨0, zero_mem _, ?_⟩
      rw [sub_zero]
      rw [MatCx.bd_zero, Submodule.mem_bot] at hb
      exact hb
    | succ k =>
      obtain ⟨w', hw'⟩ := hb
      refine ⟨S.Cz.dl k (fun j ↦ ((w' j).val : ℤ_[ℓ])), ⟨_, rfl⟩, ?_⟩
      rw [map_sub]
      change _ - MatCx.vmap _ _ (S.Cz.d k *ᵥ _) = 0
      rw [MatCx.vmap_mulVec, S.Cz_map, sub_eq_zero, ← hw']
      change (S.C ν).d k *ᵥ w' = _
      congr 1
      funext j
      rw [MatCx.vmap_apply, Function.comp_apply, map_natCast, ZMod.natCast_zmod_val]
  obtain ⟨u, hu⟩ : ∃ u : Fin (r i) → ℤ_[ℓ], z - b = ((ℓ : ℤ_[ℓ]) ^ (ν + 1)) • u := by
    have hj : ∀ j, ∃ a : ℤ_[ℓ], a * (ℓ : ℤ_[ℓ]) ^ (ν + 1) = (z - b) j := fun j ↦ by
      rw [← Ideal.mem_span_singleton', ← PadicInt.ker_toZModPow, RingHom.mem_ker]
      exact congr_fun hb0 j
    choose u hu using hj
    exact ⟨u, funext fun j ↦ by rw [Pi.smul_apply, smul_eq_mul, mul_comm, hu j]⟩
  have hbz : (b : Fin (r i) → ℤ_[ℓ]) ∈ S.Cz.cyc i := S.Cz.bd_le_cyc i hbB
  have huc : u ∈ S.Cz.cyc i := by
    rw [MatCx.mem_cyc]
    have h1 : S.Cz.d i *ᵥ (z - b) = 0 := by
      rw [Matrix.mulVec_sub, (S.Cz.mem_cyc).mp hz, (S.Cz.mem_cyc).mp hbz, sub_zero]
    rw [hu, Matrix.mulVec_smul] at h1
    exact (smul_eq_zero.mp h1).resolve_left (pow_ne_zero _ (ellZ_ne_zero ℓ))
  refine ⟨S.Cz.cls ⟨u, huc⟩, ?_⟩
  have hsplit : (⟨z, hz⟩ : S.Cz.cyc i) = ((ℓ : ℤ_[ℓ]) ^ (ν + 1)) • ⟨u, huc⟩ + ⟨b, hbz⟩ :=
    Subtype.ext (by rw [Submodule.coe_add, Submodule.coe_smul, ← hu, sub_add_cancel])
  have h0 : (Submodule.Quotient.mk ⟨b, hbz⟩ : S.Cz.H i) = 0 :=
    (S.Cz.cls_eq_zero_iff ⟨b, hbz⟩).mpr hbB
  change (Submodule.Quotient.mk ⟨z, hz⟩ : S.Cz.H i) = _
  rw [hsplit, Submodule.Quotient.mk_add, Submodule.Quotient.mk_smul, h0, add_zero]

variable {X : Scheme.{0}} {g : X ⟶ X} {N : ℕ}

end Padic

end WeilConjectures.PoincareDuality
end

end
