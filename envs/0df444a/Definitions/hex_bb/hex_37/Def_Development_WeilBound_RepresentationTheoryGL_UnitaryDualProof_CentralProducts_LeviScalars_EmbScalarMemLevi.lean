-- Prove2me | Definitions.hex_bb.hex_37.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_CentralProducts_LeviScalars_EmbScalarMemLevi
-- name    : Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_CentralProducts_LeviScalars_EmbScalarMemLevi
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-29T07:24:14.111269+00:00
-- url     : https://prove2.me/theorems/bb37203d-fa37-5201-b410-4d688cf2d147
-- title:
--   Emb Scalar Mem Levi
-- statement:
--   Definitions and structural lemmas for Emb Scalar Mem Levi, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/UnitaryDualProof/CentralProducts/LeviScalars/EmbScalarMemLevi.lean

import Definitions.hex_e8.hex_f4.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_CentralProducts_TopProdD
import Definitions.hex_0d.hex_64.Def_Development_WeilBound_RepresentationTheoryGL_GenericUnitaryGL_WhittakerCuspidal_UnipBEqUnipotent
import Definitions.hex_9f.hex_2a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DerCharEqOneOfMemUnipRad
import Definitions.hex_75.hex_af.Def_GroundTheory_AutomorphicForms_AdmissibleFiniteLength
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
namespace PositivityTheory.RgUd.Prod.LF
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
def bb (n N : ℕ) : Fin N → Bool := fun i => decide (n ≤ (i : ℕ))
def dd (n N : ℕ) (x : kˣ) : Fin N → k := fun i => if (i : ℕ) < n then (x : k) else 1
variable (k)
end PositivityTheory.RgUd.Prod.LF


