-- Prove2me | solution 1 for GlobalTheory.AdelicPointsAt.range_emb_iff_smul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-08T01:57:18.923023+00:00
-- url     : https://prove2.me/submissions/c1d91811-1c54-4d42-a8c0-61894328abf3

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_8d.hex_43.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OneMemKAtAlt
import Definitions.hex_b8.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_IwasawaIsotropicStabilizerInertPlace
import Definitions.hex_1f.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalEmbeddingRangeCharacterization
import Theorems.hex_e1.hex_47.Thm_GlobalTheory_AdelicPointsAt_mem_range_emb_iff
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range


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
noncomputable section
namespace GlobalTheory.AdelicPointsAt
theorem _root_.solution : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E)
    (n : ℕ) (J : Matrix (Fin n) (Fin n) E) (v : Pl F) (g : GAd σ J), g ∈ (emb σ J v).range ↔
      ∀ u : AF F, evFin F v u = 0 → u • ((HA.mat (AF F) σ J g : Matrix (Fin n) (Fin n) (AF F ⊗[F] E)) - 1) = 0 :=
  fun _ _ _ _ _ _ _ _ _ _ v g => GlobalTheory.AdelicPointsAt.mem_range_emb_iff v g
end GlobalTheory.AdelicPointsAt
