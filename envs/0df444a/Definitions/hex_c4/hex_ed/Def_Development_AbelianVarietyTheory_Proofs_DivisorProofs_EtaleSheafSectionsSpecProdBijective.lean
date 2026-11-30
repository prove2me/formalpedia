-- Prove2me | Definitions.hex_c4.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleSheafSectionsSpecProdBijective
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleSheafSectionsSpecProdBijective
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-29T19:17:26.270237+00:00
-- url     : https://prove2.me/theorems/c4edf3ef-d205-5ecf-9b23-d56105cb4251
-- title:
--   Etale Sheaf Sections Spec Prod Bijective
-- statement:
--   Definitions and structural lemmas for Etale Sheaf Sections Spec Prod Bijective, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EtaleSheafSectionsSpecProdBijective.lean

import Mathlib
import Definitions.hex_e0.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DivisorSupportCondition
import Definitions.hex_47.hex_fc.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SecClass
import Definitions.hex_f9.hex_73.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleSheafSectionsExtAndGlue
import Definitions.hex_34.hex_43.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleLocallyIffAffineEtalePointCover
import Theorems.hex_cd.hex_83.Thm_GroundTheory_GroupCoh_cupCochainsTensor_tmul
import Theorems.hex_8b.hex_c3.Thm_GroundTheory_ProfCoh_isDiscreteRep_apply
import Theorems.hex_58.hex_aa.Thm_GroundTheory_ProfCoh_mem_stabilizer
import Theorems.hex_17.hex_c3.Thm_GroundTheory_ProfCoh_nestedLinearEquiv_apply
import Theorems.hex_9d.hex_3e.Thm_P2M_GroundTheory_GroupCoh_cup__apply_a78771e4f336
import Theorems.hex_2f.hex_46.Thm_P2M_GroundTheory_ProfCoh_cup_cohomology__693c574bced6
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.GroupCoh.cupCochainsTensor_tmul
attribute [local simp] GroundTheory.ProfCoh.isDiscreteRep_apply
attribute [local simp] GroundTheory.ProfCoh.mem_stabilizer
attribute [local simp] GroundTheory.ProfCoh.nestedLinearEquiv_apply
attribute [local simp] P2M_GroundTheory_GroupCoh_cup__apply_a78771e4f336
attribute [local simp] P2M_GroundTheory_ProfCoh_cup_cohomology__693c574bced6


set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC
namespace GlobalTheory.EtC.SecProd
variable (A B : Type) [CommRing A] [CommRing B]
instance : IsOpenImmersion (Spec.map (CommRingCat.ofHom (RingHom.fst A B))) := by
  let := (RingHom.fst A B).toAlgebra
  exact IsOpenImmersion.of_isLocalization (1, 0)
instance : IsOpenImmersion (Spec.map (CommRingCat.ofHom (RingHom.snd A B))) := by
  let := (RingHom.snd A B).toAlgebra
  exact IsOpenImmersion.of_isLocalization (0, 1)
end GlobalTheory.EtC.SecProd
namespace GlobalTheory.EtC.SecProd
variable (A B : Type) [CommRing A] [CommRing B]
def facSieve : Sieve (Spec (CommRingCat.of (A × B))) where
  arrows := fun _ g => (∃ w, g = w ≫ Spec.map (CommRingCat.ofHom (RingHom.fst A B))) ∨
    (∃ w, g = w ≫ Spec.map (CommRingCat.ofHom (RingHom.snd A B)))
  downward_closed := by
    rintro W V g (⟨w, rfl⟩ | ⟨w, rfl⟩) k
    · exact Or.inl ⟨k ≫ w, by simp⟩
    · exact Or.inr ⟨k ≫ w, by simp⟩
end GlobalTheory.EtC.SecProd
namespace GlobalTheory.EtC
end GlobalTheory.EtC


