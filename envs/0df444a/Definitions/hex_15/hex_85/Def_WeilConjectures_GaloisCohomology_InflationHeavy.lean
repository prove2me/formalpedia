-- Prove2me | Definitions.hex_15.hex_85.Def_WeilConjectures_GaloisCohomology_InflationHeavy
-- name    : WeilConjectures_GaloisCohomology_InflationHeavy
-- status  : Definition
-- author  : @Idealson
-- created : 2026-11-30T19:14:25.358837+00:00
-- url     : https://prove2.me/theorems/158554a3-5dac-5c87-94a4-e2d6fcc167dd
-- title:
--   Coinduced modules are acyclic for subgroups and quotients
-- statement:
--   For the coinduced module $\operatorname{Coind}A$ of $G$: $H^{n+1}(G,\operatorname{Coind}A)=0$ (`isZero_freeMod`), the same holds after restriction to any subgroup $K$ (`isZero_res_freeMod`), and for a normal subgroup $H$ the invariants $(\operatorname{Coind}A)^H$ are acyclic for $G/H$ (`isZero_quotientToInvariants_freeMod`). These are the inputs of the inflation–restriction sequence by dimension shifting.
--
--   **Formalization Note.** Companion file of `WeilConjectures_GaloisCohomology_Inflation`: it holds the results of that file whose proofs use separately published theorems (imported as statements), so that the main file stays free of them.
-- source:
--   Serre, Local Fields, Ch. VII, §5–6; not checked in the PDF. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_3a.hex_ae.Def_WeilConjectures_GaloisCohomology_Transfer
import Theorems.hex_04.hex_16.Thm_WeilConjectures_GaloisCohomology_isZero_of_coinduced
import Definitions.hex_09.hex_2c.Def_WeilConjectures_GaloisCohomology_Inflation

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Coinduced modules are acyclic for subgroups and quotients -/

noncomputable section

universe u

open CategoryTheory Limits

namespace WeilConjectures.GaloisCohomology

variable {k G : Type u} [CommRing k] [Group G]

section Coinduced

variable (A : Rep.{u} k G)

theorem isZero_freeMod (n : ℕ) : IsZero (groupCohomology (freeMod A) (n + 1)) := by
  refine isZero_of_coinduced (freeMod A) (V := A)
    { toFun f := f.1 1, map_add' _ _ := rfl, map_smul' _ _ := rfl } ⟨fun f f' h ↦ ?_, fun F ↦ ?_⟩ n
  · ext x
    have := congr_fun h x
    change f.1 (1 * x) = f'.1 (1 * x) at this
    simpa using this
  · refine ⟨freeMk A F, funext fun g ↦ ?_⟩
    change F (1 * g) = F g
    rw [one_mul]

theorem isZero_res_freeMod (K : Subgroup G) (n : ℕ) :
    IsZero (groupCohomology (Rep.res K.subtype (freeMod A)) (n + 1)) := by
  refine isZero_of_coinduced (Rep.res K.subtype (freeMod A)) (V := G ⧸ K → A)
    { toFun f q := f.1 q.out, map_add' _ _ := rfl, map_smul' _ _ := rfl }
    ⟨fun f f' h ↦ ?_, fun F ↦ ?_⟩ n
  · ext x
    obtain ⟨c, hc⟩ := QuotientGroup.mk_out_eq_mul K x
    have := congr_fun (congr_fun h c⁻¹) (x : G ⧸ K)
    simp only [LinearMap.coe_mk, AddHom.coe_mk] at this
    change f.1 ((x : G ⧸ K).out * (c⁻¹ : K)) = f'.1 ((x : G ⧸ K).out * (c⁻¹ : K)) at this
    rwa [hc, Subgroup.coe_inv, mul_inv_cancel_right] at this
  · have hmem : ∀ x : G, (QuotientGroup.mk x : G ⧸ K).out⁻¹ * x ∈ K := fun x ↦ by
      obtain ⟨c, hc⟩ := QuotientGroup.mk_out_eq_mul K x
      rw [hc]; simp
    refine ⟨freeMk A fun x ↦ F ⟨_, hmem x⟩ (x : G ⧸ K), funext fun c ↦ funext fun q ↦ ?_⟩
    change F ⟨_, hmem (q.out * c)⟩ ((q.out * c : G) : G ⧸ K) = F c q
    have hq : ((q.out * c : G) : G ⧸ K) = q := by
      rw [QuotientGroup.mk_mul_of_mem _ c.2, QuotientGroup.out_eq']
    suffices ∀ q' : G ⧸ K, q' = q → ∀ hm : q'.out⁻¹ * (q.out * c) ∈ K,
        F ⟨_, hm⟩ q' = F c q from this _ hq _
    rintro q' rfl hm
    congr 1
    ext
    simp

variable (H : Subgroup G) [H.Normal]

theorem isZero_quotientToInvariants_freeMod (n : ℕ) :
    IsZero (groupCohomology ((freeMod A).quotientToInvariants H) (n + 1)) := by
  refine isZero_of_coinduced ((freeMod A).quotientToInvariants H) (V := A)
    { toFun f := f.1.1 1, map_add' _ _ := rfl, map_smul' _ _ := rfl }
    ⟨fun f f' h ↦ ?_, fun F ↦ ?_⟩ n
  · ext x
    have := congr_fun h (x : G ⧸ H)
    change f.1.1 (1 * x) = f'.1.1 (1 * x) at this
    simpa using this
  · have hinv : freeMk A (fun x ↦ F (x : G ⧸ H)) ∈
        Representation.invariants ((freeMod A).ρ.comp H.subtype) := fun h ↦ by
      refine Subtype.ext (funext fun x ↦ ?_)
      change F ((x * h : G) : G ⧸ H) = F (x : G ⧸ H)
      rw [QuotientGroup.mk_mul_of_mem _ h.2]
    refine ⟨⟨_, hinv⟩, funext fun q ↦ ?_⟩
    induction q using QuotientGroup.induction_on with | H g =>
    change F ((1 * g : G) : G ⧸ H) = F (g : G ⧸ H)
    rw [one_mul]

end Coinduced

end WeilConjectures.GaloisCohomology


