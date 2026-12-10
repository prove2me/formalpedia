-- Prove2me | Definitions.hex_93.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_HostHomToColumnFieldHomMemPeriodLatticeIff
-- name    : Development_AbelianVarietyTheory_Proofs_SatakeParameters_HostHomToColumnFieldHomMemPeriodLatticeIff
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-10T14:42:46.953206+00:00
-- url     : https://prove2.me/theorems/93c38c2f-7209-5419-a0d6-1a1819cb2723
-- title:
--   Host Hom To Column Field Hom Mem Period Lattice Iff
-- statement:
--   Definitions and structural lemmas for Host Hom To Column Field Hom Mem Period Lattice Iff, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/HostHomToColumnFieldHomMemPeriodLatticeIff.lean

import Mathlib
import Definitions.hex_e8.hex_53.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_UnderTie
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.UG Formalism.L2.Col Formalism.L2.Ker Formalism.L2.DIV Formalism.L2.Forms Formalism.L2.PairingIndexBounds.F Formalism.MainNotions.G.KAat GlobalTheory.TwU GlobalTheory.TwV
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
namespace GlobalTheory.TwV.SeamPer
section Gen
variable {E E' : Type} [Field E] [Field E'] (e : E ≃+* E') {a b : ℕ}
def trHom (x : HomE E a b) : HomE E' a b := Matrix.toLin' ((LinearMap.toMatrix' x).map e)
end Gen
end GlobalTheory.TwV.SeamPer
end


