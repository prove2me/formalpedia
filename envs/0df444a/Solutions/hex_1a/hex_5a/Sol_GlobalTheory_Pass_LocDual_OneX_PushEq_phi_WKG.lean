-- Prove2me | solution 1 for GlobalTheory.Pass.LocDual.OneX.PushEq.phi_WKG
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T03:19:28.62069+00:00
-- url     : https://prove2.me/submissions/06df39ae-dafd-4de9-8c8a-75dbe25734c1

import Mathlib
import Definitions.hex_04.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SpanLStable
import Definitions.hex_c9.hex_6d.Def_Formalism_LocalRingCardinality_SpanPowerMembership_NDLocE
import Definitions.hex_c5.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SplitOfClosure
import Definitions.hex_f3.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_PotentiallyCrystallineModuleEqCrystallineRestricStatement
import Definitions.hex_79.hex_76.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_EOsurjOneX

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.MainNotions Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N Formalism.WeaklyAdmissibleFiltrations NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Module GlobalTheory.Pass Formalism.MainNotions.PairedCharacterCondition GlobalTheory.Pass.LocDual GlobalTheory.Pass.LocDual.OneX
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 400000
noncomputable section
open GlobalTheory GlobalTheory.Pass GlobalTheory.Pass.LocDual GlobalTheory.Pass.LocDual.OneX GlobalTheory.Pass.LocDual.OneX.PushEq
variable {D : D7} (i : D.nd.Loc) (w : HeightOneSpectrum (𝓞 D.host.E)) (hw : w ∈ placesOver D.host.E (D.nd.l i))
namespace GlobalTheory.Pass.LocDual.OneX.PushEq
theorem _root_.solution {k : ℕ} (M : GE D.nd →* Matrix (Fin k) (Fin k) (D.nd.O i)) (g : Br.G D.nbr i w hw)
    (z : KOG (D.nd.O i) k) :
    Br.phi (D.nbr i w hw) k (WKG M (gl i w hw g) z) =
      repD (Br.locLat D.nbr i w hw M) g (Br.phi (D.nbr i w hw) k z) := by
  obtain ⟨u, rfl⟩ := Submodule.Quotient.mk_surjective _ z
  change Submodule.Quotient.mk (Br.vecS (D.nbr i w hw) k ((matRep (mapM (toK D.nd i) M) _) u)) =
    Submodule.Quotient.mk ((matRep (Br.loc D.nbr i w hw M) g) (Br.vecS (D.nbr i w hw) k u))
  congr 1
  exact (loc_mulVec i w hw M g u).symm
end GlobalTheory.Pass.LocDual.OneX.PushEq
