-- Prove2me | solution 1 for GlobalTheory.T.local_stabilizer_preserves_adelic_lattice
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-08T05:41:50.810787+00:00
-- url     : https://prove2.me/submissions/e2f55c2b-1a30-4a8c-b682-ad0678b9a6d6

import Mathlib
import Definitions.hex_4e.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalStabilizerPreservesAdelicLattice
import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_8d.hex_43.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OneMemKAtAlt
import Definitions.hex_b8.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_IwasawaIsotropicStabilizerInertPlace
import Definitions.hex_8a.hex_94.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalStabilizerPreservesAdelicLatticeStatement
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb
import Theorems.hex_f6.hex_83.Thm_GlobalTheory_AutMult_IsTensorMap_apply
import Theorems.hex_fe.hex_90.Thm_GlobalTheory_CuspRep_CuspSub_HasCentral_apply
import Theorems.hex_41.hex_63.Thm_GlobalTheory_LatHatStab_mulVec_mem_latHat


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.IndLine
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E)
    (n : ℕ) (J : Matrix (Fin n) (Fin n) E) (X : Spc F E n) (v : Pl F), ∀ k ∈ stabLoc σ J X.L v,
      ∀ z ∈ latHat X, (HA.mat (AF F) σ J (emb σ J v k) : Matrix (Fin n) (Fin n) (AE F E)) *ᵥ z ∈ latHat X := by
  first | exact @GlobalTheory.LatHatStab.mulVec_mem_latHat | exact GlobalTheory.LatHatStab.mulVec_mem_latHat | (intros; apply GlobalTheory.LatHatStab.mulVec_mem_latHat <;> assumption)
end _root_.GlobalTheory.T
