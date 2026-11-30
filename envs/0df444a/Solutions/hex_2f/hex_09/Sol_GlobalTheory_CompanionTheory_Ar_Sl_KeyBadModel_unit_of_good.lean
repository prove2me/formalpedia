-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Sl.KeyBadModel.unit_of_good
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T16:52:41.953137+00:00
-- url     : https://prove2.me/submissions/500d3fab-421d-4a89-ba7a-48bf1598c403

import Mathlib
import Definitions.hex_1d.hex_f5.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_KeyBadSt
import Definitions.hex_e6.hex_67.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_KeyPBOfKeyOver
import Theorems.hex_4f.hex_d1.Thm_GlobalTheory_CompanionTheory_Ar_Sl_KeyBadModel_keyPB_of_keyOver

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Sl GlobalTheory.CompanionTheory.Ar.Sl.KeyBadModel
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField MeasureTheory
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi
open GroundTheory.Heights₂.Heights TensorProduct
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E}
namespace GlobalTheory.CompanionTheory.Ar.Sl.KeyBadModel
theorem _root_.solution (κ : GlobalTheory.KeyCl.Rule) (hκ : GlobalTheory.KeyCl.UnitSp κ) {R K : Type} [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] [Field K] [CharZero K] [Algebra R K] [IsFractionRing R K] (t : SAB H (Sp R))
    (th : t.PP.L.Sec) (x : KeyIn K) (v : Fin x.P.g → (epsR R ⟶ t.G)) (h : KeyOver (algebraMap R K) t th x v)
    (hv : IsLieBasis v) (hab : IsAbelianScheme t.G) (hd : SmoothOfRelativeDimension x.P.g t.G.hom)
    (hs : Out.Sym t.G t.PP.L) (ha : Out.RelAmple t.G t.PP.L) (hk : Out.KTriv t.G t.PP.L)
    (hth : ∀ s : Sp R, ∃ y : t.G.left, t.G.hom y = s ∧ y ∈ Out.nonzeroLocus th) :
    ∃ u : Rˣ, (κ K x : K) = algebraMap R K u := by
  obtain ⟨u, hu, -⟩ := hκ R K _ x (keyPB_of_keyOver _ t th x v hv hab hd hs ha hk hth h)
  exact ⟨u, hu⟩
end GlobalTheory.CompanionTheory.Ar.Sl.KeyBadModel
