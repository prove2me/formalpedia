-- Prove2me | Definitions.hex_5b.hex_de.Def_Formalism_LocalToGlobal_LatticeGeometry_OperatorNormFibers_PExtInvMuA
-- name    : Formalism_LocalToGlobal_LatticeGeometry_OperatorNormFibers_PExtInvMuA
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-28T03:49:51.156636+00:00
-- url     : https://prove2.me/theorems/5bdee058-e24b-4e24-a160-cf6c04f862a3
-- title:
--   PExt Inv Mu A
-- statement:
--   Definitions and structural lemmas for PExt Inv Mu A, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/LatticeGeometry/OperatorNormFibers/PExtInvMuA.lean

import Definitions.hex_f4.hex_12.Def_Formalism_LocalToGlobal_LatticeGeometry_OperatorNormFibers_StExtInv
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module NumberField TensorProduct
noncomputable section
namespace Formalism.L2.Geo.ExtensionFiltration.ExtInvMu
open Formalism.BasicNotions Formalism.HN Formalism.HermitianLatticesTheory Formalism.L2.GlobalTheoryTheory.HLatOps Formalism.L2.Geo.ExtensionFiltration.ExtInvSk
section Ext
variable {K : Type} [Field K] [NumberField K] [StarRing K]
  (K' : Type) [Field K'] [NumberField K'] [StarRing K'] [Algebra K K']
abbrev e1 (A : HLat K) (x : A.V) : (baseChange K' A).V := ((1 : K') ⊗ₜ[K] x : K' ⊗[K] A.V)
end Ext
end Formalism.L2.Geo.ExtensionFiltration.ExtInvMu


