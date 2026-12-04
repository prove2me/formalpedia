-- Prove2me | Definitions.hex_07.hex_40.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RedMUMatMove
-- name    : Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RedMUMatMove
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-03T13:48:46.94386+00:00
-- url     : https://prove2.me/theorems/0740966d-8df8-5ad7-8063-820c9a73bd89
-- title:
--   Red MUMat Move
-- statement:
--   Definitions and structural lemmas for Red MUMat Move, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/RedMUMatMove.lean

import Mathlib
import Definitions.hex_37.hex_69.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_FinCongMemLevEnv
import Definitions.hex_2c.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LiftsSpanOfOnto
import Definitions.hex_ce.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DetReducedBlockEqResidueDet
import Definitions.hex_9c.hex_df.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_DetSubMemOfConj
import Definitions.hex_6b.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_FinitePartPreservesFormDetNormOneStatement
import Theorems.hex_49.hex_4a.Thm_GlobalTheory_Published_HasseNorm_cm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism Formalism.IndefR Formalism.IndefR.FWT Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.L2.Pj Formalism.IndefR.Datum
open scoped TensorProduct Matrix
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace GlobalTheory.AdjMove
section Ring
variable {A R k : Type} [CommRing A] [CommRing R] [CommRing k] {m n : ℕ}
def adj (φ : A →+* R) (C : Matrix (Fin m) (Fin m) R) (B : Matrix (Fin n) (Fin n) R) (Z : Fin m → Fin n → A) :
    Matrix (Fin m) (Fin n) R := C * (Matrix.of Z).map φ * B
def lft (c : R) (P Q : Matrix (Fin m) (Fin m) R) : Matrix (Fin m) (Fin m) R := c • (P * Q)
end Ring
variable {D : D7}
noncomputable def barSwap (D : D7) : Af D.host.F ⊗[D.host.F] D.host.E →+* EAf D :=
  (Lev.swapAE D).comp (sigR (Af D.host.F) D.sp.cm.sig)
end GlobalTheory.AdjMove


