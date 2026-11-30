-- Prove2me | Definitions.hex_70.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_DetJacobianFormalModuleMatrixEqConstMulUnit
-- name    : Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_DetJacobianFormalModuleMatrixEqConstMulUnit
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-29T04:59:23.634863+00:00
-- url     : https://prove2.me/theorems/70d79cd5-bbbd-5fcc-a32b-1770c52ee36a
-- title:
--   Det Jacobian Formal Module Matrix Eq Const Mul Unit
-- statement:
--   Definitions and structural lemmas for Det Jacobian Formal Module Matrix Eq Const Mul Unit, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/RingsOfIntegers/DetJacobianFormalModuleMatrixEqConstMulUnit.lean

import Mathlib
import Definitions.hex_4f.hex_58.Def_Development_AbelianVarietyTheory_Definitions_PlaceAdaptation_AdaptStd
import Definitions.hex_d2.hex_21.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_MvPowerSeriesSubstConstTermsLocalAlgHomSpec
import Definitions.hex_03.hex_44.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_FormalGroupLawCompMulNZero
import Definitions.hex_4c.hex_86.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_GermPointsNoConstantTermFirstZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open MvPowerSeries ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ ReciprocityTheory.ChartRestriction.G.TB IsLocalRing
namespace GlobalTheory.PlaceInt.MatJac
open GlobalTheory.GaugeAdjoint
section General
variable {R : Type} [CommRing R] {d n : ℕ} (G : FGLaw R d)
def invJ (z : Pt R n d) (a l : Fin d) : PS R n d := ev ![z, 0] (pderiv R ((1 : Fin 2), l) (G.F a))
def invD (q : Fin n × Fin d) (f : PS R n d) : PS R n d :=
  ∑ c, pderiv R (q.1, c) f * invJ G (pt R d q.1) c q.2
def Inv (z : Pt R n d) : Prop :=
  (∀ i, constantCoeff (z i) = 0) ∧
    ∀ q : Fin n × Fin d, ∃ u : Fin d → R, ∀ a, invD G q (z a) = ∑ l, invJ G z a l * C (u l)
def blockJ (z : Fin n → Pt R n d) : Matrix (Fin n × Fin d) (Fin n × Fin d) (PS R n d) :=
  Matrix.of fun p q => if p.1 = q.1 then invJ G (z p.1) p.2 q.2 else 0
end General
section Local
variable {V : Type} [CommRing V] [IsDomain V] [IsDiscreteValuationRing V]
  [IsAdicComplete (maximalIdeal V) V] [CharZero V] {d : ℕ}
end Local
end GlobalTheory.PlaceInt.MatJac


