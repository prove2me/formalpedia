-- Prove2me | Definitions.hex_ed.hex_43.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinsumDoubleCosetFoldIntermediateSubgroup
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinsumDoubleCosetFoldIntermediateSubgroup
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-29T18:43:33.641253+00:00
-- url     : https://prove2.me/theorems/ed436fa1-9e43-58ab-aac2-c039831ba384
-- title:
--   Finsum Double Coset Fold Intermediate Subgroup
-- statement:
--   Definitions and structural lemmas for Finsum Double Coset Fold Intermediate Subgroup, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FinsumDoubleCosetFoldIntermediateSubgroup.lean

import Mathlib
import Definitions.hex_e4.hex_f6.Def_Development_AbelianVarietyTheory_Definitions_Divisors_PointSide
import Definitions.hex_46.hex_35.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinsumFiberwiseOfFiniteSupportComplex
import Theorems.hex_13.hex_3a.Thm_Formalism_FrobeniusOrbits_Final_conj
import Theorems.hex_c9.hex_9d.Thm_Formalism_L2_Host_Frame_conj
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.LKCount
namespace GlobalTheory.ConjugateFold
variable {G : Type} [Group G]
end GlobalTheory.ConjugateFold
namespace GlobalTheory.ConjugateFold
variable {G : Type} [Group G]
noncomputable def foldMap (Γ' T K : Subgroup G) (hΓT : Γ' ≤ T) (y : G)
    (p : DoubleCoset.Quotient ((Γ'.subgroupOf T : Subgroup T) : Set T)
      (((T ⊓ K.map (MulAut.conj y).toMonoidHom).subgroupOf T : Subgroup T) : Set T)) :
    {q : DoubleCoset.Quotient (Γ' : Set G) (K : Set G) //
      DoubleCoset.mk T K (Quotient.out q) = DoubleCoset.mk T K y} :=
  ⟨DoubleCoset.mk Γ' K (((Quotient.out p : T) : G) * y), by
    obtain ⟨g, k, hg, hk, he⟩ := DoubleCoset.mk_out_eq_mul Γ' K (((Quotient.out p : T) : G) * y)
    rw [he, DoubleCoset.eq]
    refine ⟨(g * ((Quotient.out p : T) : G))⁻¹, T.inv_mem (T.mul_mem (hΓT hg) (Quotient.out p).2),
      k⁻¹, K.inv_mem hk, by group⟩⟩
end GlobalTheory.ConjugateFold
namespace GlobalTheory.ConjugateFold
variable {G : Type} [Group G]
end GlobalTheory.ConjugateFold
namespace GlobalTheory
end GlobalTheory


