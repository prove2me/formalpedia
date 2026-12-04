-- Prove2me | Definitions.hex_b4.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ValuedInvMulLe
-- name    : Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ValuedInvMulLe
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-04T06:44:24.693799+00:00
-- url     : https://prove2.me/theorems/b41d6bca-4db7-5945-89f2-5269e001b4e6
-- title:
--   Valued Inv Mul Le
-- statement:
--   Definitions and structural lemmas for Valued Inv Mul Le, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ValuedInvMulLe.lean

import Definitions.hex_7a.hex_e4.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_LatAtLattice
import Definitions.hex_a8.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ValuedLtOfMem
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Col Formalism.L2.DIV Formalism.L2.Ker Formalism.UG Formalism.L2.Forms GlobalTheory.Mem GlobalTheory.Mem.Chr GlobalTheory.Mem.Col2 GlobalTheory.Mem.Col2.TC Matrix
attribute [local instance] GlobalTheory.Mem.Col2.starE Formalism.BasicNotions.Host.cmStar
noncomputable section
namespace GlobalTheory.Mem.Col2.Splice
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] [StarRing E]
section Splice
variable (hc : CMData F E)
local notation "σ" => Formalism.UG.sigR (CMData.sig hc) (FiniteAdeleRing (𝓞 F) F)
def splice {n : ℕ} (P : HeightOneSpectrum (𝓞 E)) (A B : Matrix (Fin n) (Fin n) (AfE F E)) :
    Matrix (Fin n) (Fin n) (AfE F E) :=
  Matrix.of fun i j => (1 - PtExist.idem F P - σ (PtExist.idem F P)) * A i j +
    (PtExist.idem F P + σ (PtExist.idem F P)) * B i j
end Splice
end GlobalTheory.Mem.Col2.Splice


