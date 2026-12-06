-- Prove2me | solution 1 for GlobalTheory.MtInType.mem_stdFrameLevelSubgroup_iff_parabolicLevel
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T04:32:20.681234+00:00
-- url     : https://prove2.me/submissions/0a5d91ae-540c-4001-b572-2ae9e06a8a4c

import Definitions.hex_97.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DatVtEq
import Definitions.hex_61.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MemRationalGLOfUnitaryGroupGramUnitGram
import Definitions.hex_fa.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_StdFrameLevelSubgroupBoundedOpenHyperspecialStatement
import Definitions.hex_31.hex_77.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DefiniteLevelFormsIffStdGroupTypeSpace
import Theorems.hex_e4.hex_cf.Thm_Formalism_BasicNotions_D7_NuFull_rank
import Theorems.hex_3e.hex_4f.Thm_Formalism_L2_DIV_mem_lev
import Theorems.hex_49.hex_4a.Thm_GlobalTheory_Published_HasseNorm_cm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice IsDedekindDomain NumberField Formalism.L2 Formalism.L2.Host Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Lev GlobalTheory.Mem GlobalTheory.Mem.R3 GlobalTheory.MtIn
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.MtInType
variable {D : D7}
variable {V : HSp D} (hr : D.R.r ≤ V.rank) (Pg Q : Finset (Pl D.host.E)) (chi xi : ∀ PP : Pl D.host.E, (kP PP)ˣ →* ℂˣ)
namespace GlobalTheory.MtInType
theorem _root_.solution (LP : LevelP Pg D.R.r ℂ) (g : Formalism.AUTREP.GAf D.host.E V.rank) :
    g ∈ stdJ (datV D V.rank hr Pg Q LP chi xi) ↔
      km D V.rank g ∈ parLev D.sp.cm (1 : Matrix (Fin V.rank) (Fin V.rank) D.host.E) 1
        (flagL (datV D V.rank hr Pg Q (LevelP.triv _ _ _) chi xi)) ∧
      rTup 1 (datV D V.rank hr Pg Q (LevelP.triv _ _ _) chi xi) (km D V.rank g) ∈ LP.H := by
  unfold stdJ
  rw [Subgroup.mem_comap, mem_lev]
  rfl
end GlobalTheory.MtInType
