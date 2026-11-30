-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.BZPhiPG.LocC.exists_uEl
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T08:55:49.68414+00:00
-- url     : https://prove2.me/submissions/a08b5e0c-3e05-42cc-ba7a-832bcf6595ff

import Mathlib
import Definitions.hex_e2.hex_5a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AvgVanish
import Definitions.hex_59.hex_05.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LocallyConstantCompactSupportUnipotent
import Definitions.hex_ee.hex_d0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MirabolicDoubleCosetDecomposition
import Definitions.hex_67.hex_d2.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MirabolicCellStructureData
import Definitions.hex_ca.hex_00.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DerivativeTwistedIso
import Definitions.hex_fa.hex_d7.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ProjectionToTwistedEigenfunctionSupport
import Definitions.hex_d0.hex_6f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsMemTwKerPolyBall
import Definitions.hex_19.hex_6a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsRepsSumEqZero
import Definitions.hex_8d.hex_9d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ContinuousMatMir
import Definitions.hex_33.hex_21.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsIntertwinerOfEquiv
import Definitions.hex_bf.hex_5a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsPolyBallOfCompact
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.BZMir GlobalTheory.BZMir.Leib GlobalTheory.RgGu.Leib GlobalTheory.CompanionTheory.BZPhiPG
open scoped TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.BZPhiPG GlobalTheory.CompanionTheory.BZPhiPG.LocC
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
namespace GlobalTheory.CompanionTheory.BZPhiPG.LocC
theorem _root_.solution (i t : ℕ) (u : Mir k ((i + 1) + t + 1)) (hu : u ∈ MirUin k ((i + 1) + t + 1)) :
    ∃ c d, u = uEl k i t c d := by
  obtain ⟨w, hw⟩ := (Subgroup.mem_subgroupOf.1 hu : ((u : Mir k ((i + 1) + t + 1)) : GL _ k) ∈ MirU k ((i + 1) + t + 1))
  refine ⟨fun a => w.toAdd (Fin.castAdd (t + 1) a), fun a => w.toAdd (Fin.natAdd (i + 1) a), ?_⟩
  apply Subtype.ext
  refine hw.symm.trans ?_
  show unip k ((i + 1) + t + 1) w = unip k ((i + 1) + (t + 1)) _
  congr 1
  let w' : Fin ((i + 1) + (t + 1)) → k := w.toAdd
  have e : Fin.append (fun a => w' (Fin.castAdd (t + 1) a)) (fun a => w' (Fin.natAdd (i + 1) a)) = w' :=
    Fin.append_castAdd_natAdd
  exact congrArg Multiplicative.ofAdd e.symm
end GlobalTheory.CompanionTheory.BZPhiPG.LocC
