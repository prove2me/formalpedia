-- Prove2me | solution 1 for Formalism.MainNotions.N.Ln03.Pf.span_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T07:24:18.48554+00:00
-- url     : https://prove2.me/submissions/b41e13dd-ed99-4cde-b29d-f1fffed5d6e2

import Definitions.hex_a6.hex_50.Def_Formalism_SharpRestriction_LevelLetterCocycles_FinalLevelsOf
import Definitions.hex_02.hex_34.Def_Formalism_SharpRestriction_LevelLetterCocycles_LevelKernelDetection_PfLvBasisCmp
import Definitions.hex_33.hex_87.Def_Formalism_SharpRestriction_LevelLetterCocycles_LevelKernelDetection_PfLvBasis

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.Ln03 Formalism.MainNotions.N.Ln03.Pf
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.MainNotions.WachCoordinates Formalism.MainNotions.WachCoordinates.Br Formalism.ExponentWindows Formalism.ExponentWindows.G Formalism.MainNotions.N.Ln03 TensorProduct
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {PD : PeriodData G Qp K₀ K B BdR} {LL : Type} [Field LL] [Algebra Qp LL]
    {O : Type} [CommRing O] [Algebra O LL] [TopologicalSpace LL]
    {v : AddValuation LL (WithTop ℚ)} {n : ℕ} [NeZero n] {W : LocWach PD LL O v n}
    {hR : Ring9 W}
namespace Formalism.MainNotions.N.Ln03.Pf
theorem _root_.solution {T : LocLat G Qp LL O} {C : Coord W (baseIdOf hR) T} {c : ZMod n} {ell : ℕ}
    {r : ℕ} {e : Fin r → C.V}
    (hBasis : Module.Basis (Fin r) (PowerSeries O) ↥((latOf C).N (c - (ell : ZMod n))))
    (hBasis_e : ∀ k, (hBasis k : C.V) = e k) :
    Submodule.span (PowerSeries O) (Set.range e) = (latOf C).N (c - (ell : ZMod n)) := by
  have h : e = ((latOf C).N (c - (ell : ZMod n))).subtype ∘ hBasis := funext fun k => (hBasis_e k).symm
  rw [h, Set.range_comp, Submodule.span_image, hBasis.span_eq, Submodule.map_top,
    Submodule.range_subtype]
end Formalism.MainNotions.N.Ln03.Pf
