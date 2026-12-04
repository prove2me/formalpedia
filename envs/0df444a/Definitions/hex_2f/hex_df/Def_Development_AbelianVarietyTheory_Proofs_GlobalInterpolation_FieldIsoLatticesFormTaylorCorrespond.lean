-- Prove2me | Definitions.hex_2f.hex_df.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_FieldIsoLatticesFormTaylorCorrespond
-- name    : Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_FieldIsoLatticesFormTaylorCorrespond
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-03T11:30:35.045151+00:00
-- url     : https://prove2.me/theorems/2fdf6b31-1e97-58bc-ba43-c64bc8de2d71
-- title:
--   Field Iso Lattices Form Taylor Correspond
-- statement:
--   Definitions and structural lemmas for Field Iso Lattices Form Taylor Correspond, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/FieldIsoLatticesFormTaylorCorrespond.lean

import Mathlib
import Definitions.hex_c1.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_TranslateMomentsAll
import Definitions.hex_5c.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_SpanImageLeOf
import Definitions.hex_38.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ThetaLatticeImageRationalHomLattice
import Definitions.hex_ac.hex_9f.Def_ReciprocityTheory_L2DbarEstimates_PlurisubharmonicCharts_ZeroDimA
import Definitions.hex_00.hex_b1.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_TaylorDiscriminants_Taylor
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.MainNotions Formalism.L2.DIV Formalism.L2.Col Formalism.L2.Ker Formalism.L2.Th1.H GlobalTheory.IndefiniteRowSideFullHecke.JetSumTable GlobalTheory.MomT
open GlobalTheory.IdealTransport GlobalTheory.ThetaLatImage
open scoped ContDiff
noncomputable section
namespace GlobalTheory.SeamTransport
section Lat
variable {D : D7} {X : Fields} (s : Seam D X) {a b : ℕ}
def matE (a b : ℕ) : HomE X.E a b ≃+ Matrix (Fin b) (Fin a) D.host.E :=
  (LinearMap.toMatrix' (R := X.E) (m := Fin b) (n := Fin a)).toAddEquiv.trans s.iE.toAddEquiv.mapMatrix
variable {cc : Ideal (𝓞 D.host.K)} {δ : ℂ} (B : Base D cc δ) (χ : TaylorLogMetric.IdE D → ℂ) (cD : D.what₂.Tau → ℂ)
end Lat
section Taylor
variable {ι κ : Type} [Fintype ι] [Fintype κ] {a b : ℕ}
end Taylor
end GlobalTheory.SeamTransport


