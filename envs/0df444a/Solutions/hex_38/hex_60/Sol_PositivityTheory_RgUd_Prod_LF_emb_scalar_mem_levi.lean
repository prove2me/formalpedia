-- Prove2me | solution 1 for PositivityTheory.RgUd.Prod.LF.emb_scalar_mem_levi
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T13:23:28.023619+00:00
-- url     : https://prove2.me/submissions/d3ef4c28-7565-43b4-a29a-d7801cedbbd6

import Definitions.hex_e8.hex_f4.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_CentralProducts_TopProdD
import Definitions.hex_0d.hex_64.Def_Development_WeilBound_RepresentationTheoryGL_GenericUnitaryGL_WhittakerCuspidal_UnipBEqUnipotent
import Definitions.hex_9f.hex_2a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DerCharEqOneOfMemUnipRad
import Definitions.hex_75.hex_af.Def_GroundTheory_AutomorphicForms_AdmissibleFiniteLength
import Definitions.hex_bb.hex_37.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_CentralProducts_LeviScalars_EmbScalarMemLevi
import Theorems.hex_e9.hex_1d.Thm_PositivityTheory_RgUd_Prod_LF_emb_scalar
import Theorems.hex_4d.hex_01.Thm_GlobalTheory_Parabolic_mem_levi
import Theorems.hex_1c.hex_80.Thm_PI_CharIdemW_scalar


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.LocGL GlobalTheory.BZMir GlobalTheory.BZMir.Leib
open PositivityTheory PositivityTheory.RgUd PositivityTheory.RgUd.Prod PositivityTheory.RgUd.Prod.LF
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
omit [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
namespace PositivityTheory.RgUd.Prod.LF
theorem _root_.solution {n t N : ℕ} (h : n + t = N) (x : kˣ) :
    emb₂ k (stdSum h) (GeneralLinearGroup.scalar (Fin n) x, 1) ∈ GroundTheory.Automorphic.Parabolic.levi k N (bb n N) := by
  rw [GroundTheory.Automorphic.Parabolic.mem_levi]
  intro i j hij
  have hne : i ≠ j := fun e => hij (e ▸ rfl)
  show ((emb₂ k (stdSum h) (GeneralLinearGroup.scalar (Fin n) x, 1) : GL (Fin N) k) :
    Matrix (Fin N) (Fin N) k) i j = 0
  rw [emb_scalar, diagonal_apply_ne _ hne]
end PositivityTheory.RgUd.Prod.LF
