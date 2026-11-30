-- Prove2me | Definitions.hex_22.hex_19.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AlgebraTools_IwFactTorus
-- name    : Development_AutomorphicArithmetic_AutomorphicVarieties_AlgebraTools_IwFactTorus
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-28T15:07:56.444357+00:00
-- url     : https://prove2.me/theorems/2219345a-d3f4-59f6-89d6-1990e5618ef5
-- title:
--   Iw Fact Torus
-- statement:
--   Definitions and structural lemmas for Iw Fact Torus, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/AlgebraTools/IwFactTorus.lean

import Definitions.hex_5a.hex_03.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AlgebraTools_HeckePairTop
import Definitions.hex_1d.hex_21.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IwahoriProjSurjective
import Definitions.hex_96.hex_a5.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AlgebraTools_IwMemIwC
import Definitions.hex_ab.hex_22.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IwahoriTraceOfBorelCasselman
import Theorems.hex_ef.hex_cc.Thm_GlobalTheory_IwahoriTraceProof_conj_mem_unipB
import Theorems.hex_58.hex_60.Thm_GlobalTheory_IwahoriTraceProof_conj_mem_unipBLower
import Theorems.hex_67.hex_f6.Thm_GlobalTheory_IwahoriTraceProof_iwahori_factorisation
import Theorems.hex_99.hex_9b.Thm_GlobalTheory_IwahoriTraceProof_mem_unipBLower
import Theorems.hex_90.hex_3c.Thm_GlobalTheory_SmGL_mem_unipB
import Theorems.hex_9c.hex_67.Thm_GlobalTheory_SmGL_val_diagT
import Theorems.hex_29.hex_c9.Thm_UpperTheory_V_AlgebraTools_memIwC

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ValuativeRel Matrix GlobalTheory.SmGL GlobalTheory.SplitWeil UpperTheory.V.Hi UpperTheory.V.AlgebraTools
namespace UpperTheory.V.AlgebraTools
open GlobalTheory.IwahoriTraceProof
section
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] {n : ℕ}
theorem unipO_le (C : Subgroup 𝓀[k]ˣ) : unipO k n ≤ iwC k n C := le_sup_of_le_left le_sup_right
theorem KOne_le (C : Subgroup 𝓀[k]ˣ) : KOne k (Fin n) ≤ iwC k n C := le_sup_of_le_left le_sup_left
theorem iwC_le (C : Subgroup 𝓀[k]ˣ) : iwC k n C ≤ iwahori k (Fin n) :=
  fun g hg => (((memIwC k n C).1 g).1 hg).1
noncomputable def torFact (C : Subgroup 𝓀[k]ˣ) : LeviFact (iwC k n C) where
  Uf := unipB k (Fin n)
  Mf := (diagT k (Fin n)).range
  Lf := unipBLower k (Fin n)
  M_U := by
    rintro _ ⟨t, rfl⟩ u hu
    exact conj_mem_unipB t hu
  M_L := by
    rintro _ ⟨t, rfl⟩ u hu
    exact conj_mem_unipBLower t hu
  uniq := by
    rintro u hu _ ⟨t, rfl⟩ l hl e
    have e' : u⁻¹ = diagT k (Fin n) t * l := inv_eq_of_mul_eq_one_right (by rw [← mul_assoc, e])
    obtain ⟨a1, a2⟩ := (mem_unipB k).1 (inv_mem hu)
    obtain ⟨b1, b2⟩ := mem_unipBLower.1 hl
    have ent : ∀ i j, (u⁻¹).val i j = (t i : k) * l.val i j := fun i j => by
      rw [e', Units.val_mul, val_diagT, diagonal_mul]
    constructor
    · rw [← inv_eq_one]
      ext i j
      rcases lt_trichotomy i j with h | rfl | h
      · rw [ent, b1 i j h, mul_zero, Units.val_one, one_apply_ne h.ne]
      · rw [a2, Units.val_one, one_apply_eq]
      · rw [a1 i j h, Units.val_one, one_apply_ne h.ne']
    · have : t = 1 := funext fun i => Units.ext (by
        have := ent i i
        rw [a2, b2, mul_one] at this
        exact this.symm)
      rw [this, map_one]
  fact g hg := by
    obtain ⟨u, hu, d, -, c, hc, rfl⟩ := iwahori_factorisation (iwC_le C hg)
    have h1 : u ∈ iwC k n C := unipO_le C hu
    have h2 : c ∈ iwC k n C := KOne_le C hc.2
    refine ⟨u, ⟨hu.1, h1⟩, _, ⟨⟨d, rfl⟩, ?_⟩, c, ⟨hc.1, h2⟩, rfl⟩
    have := mul_mem (inv_mem h1) (mul_mem hg (inv_mem h2))
    rwa [mul_inv_cancel_right, inv_mul_cancel_left] at this
end
end UpperTheory.V.AlgebraTools


