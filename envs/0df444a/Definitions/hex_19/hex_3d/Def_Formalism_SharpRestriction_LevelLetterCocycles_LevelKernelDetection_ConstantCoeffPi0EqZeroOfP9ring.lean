-- Prove2me | Definitions.hex_19.hex_3d.Def_Formalism_SharpRestriction_LevelLetterCocycles_LevelKernelDetection_ConstantCoeffPi0EqZeroOfP9ring
-- name    : Formalism_SharpRestriction_LevelLetterCocycles_LevelKernelDetection_ConstantCoeffPi0EqZeroOfP9ring
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-03T21:57:41.483389+00:00
-- url     : https://prove2.me/theorems/193d80af-e000-56aa-81a3-48a6d056d300
-- title:
--   Constant Coeff Pi0 Eq Zero Of P9ring
-- statement:
--   Definitions and structural lemmas for Constant Coeff Pi0 Eq Zero Of P9ring, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/LevelKernelDetection/ConstantCoeffPi0EqZeroOfP9ring.lean

import Definitions.hex_cd.hex_25.Def_Formalism_SharpRestriction_LevelLetterCocycles_LevelKernelDetection_CrystallineToDeRhamInjective
import Definitions.hex_02.hex_34.Def_Formalism_SharpRestriction_LevelLetterCocycles_LevelKernelDetection_PfLvBasisCmp
import Theorems.hex_12.hex_dc.Thm_Formalism_MainNotions_N_Ln03_Pf_lvBasis_cmp_add
import Theorems.hex_75.hex_8b.Thm_Formalism_MainNotions_N_Ln03_Pf_lvBasis_cmp_congr

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace Formalism.MainNotions.N.Ln03.Pf
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.MainNotions.WachCoordinates Formalism.MainNotions.WachCoordinates.Br Formalism.ExponentWindows Formalism.ExponentWindows.G TensorProduct Formalism.MainNotions.N.Ln03
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {PD : PeriodData G Qp K₀ K B BdR} {LL : Type} [Field LL] [Algebra Qp LL]
    {O : Type} [CommRing O] [Algebra O LL] [TopologicalSpace LL]
    {v : AddValuation LL (WithTop ℚ)} {n : ℕ} [NeZero n] {W : LocWach PD LL O v n}
    {Lb : LevB W} {hR : Ring9 W} {uZ : ℤ_[PD.p]ˣ} {ιZ : ℤ_[PD.p] →+* O}
def comparisonOnLetter {T : LocLat G Qp LL O} (C : Coord W (baseIdOf hR) T) (i : ZMod n) :
    ↥((latOf C).N i) →+ T.V ⊗[Qp] B where
  toFun y := W.cmp T ⟨C.t i y, y.2⟩
  map_zero' := by
    rw [← map_zero (W.cmp T)]
    exact lvBasis_cmp_congr _ _ (C.t_zero i)
  map_add' y y' := by
    rw [← lvBasis_cmp_add y.2 y'.2 ((W.N T).add_mem y.2 y'.2)]
    exact lvBasis_cmp_congr _ _ (C.t_add i _ _)
end Formalism.MainNotions.N.Ln03.Pf


