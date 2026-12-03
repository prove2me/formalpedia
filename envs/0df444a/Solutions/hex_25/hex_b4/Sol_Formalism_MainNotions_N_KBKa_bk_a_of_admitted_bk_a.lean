-- Prove2me | solution 1 for Formalism.MainNotions.N.KBKa.bk_a_of_admitted_bk_a
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-02T18:51:03.686199+00:00
-- url     : https://prove2.me/submissions/4e1b2cdd-1ad7-4f2b-9997-d6aa33b6e4e2

import Definitions.hex_8a.hex_7d.Def_Formalism_AdmissibleDesigns_FiniteClassesContinuousLattice
import Definitions.hex_fe.hex_93.Def_Formalism_AdmissibleDesigns_SelfGood
import Definitions.hex_28.hex_84.Def_Formalism_AdmissibleDesigns_CoboundaryMemFiniteClasses
import Theorems.hex_68.hex_9d.Thm_Formalism_MainNotions_N_KBKa_bka_gen
import Theorems.hex_60.hex_68.Thm_Formalism_MainNotions_N_KBKa_over_of_row
import Theorems.hex_9f.hex_bc.Thm_Formalism_MainNotions_N_KBKa_iotaHomeo_rec
import Theorems.hex_8d.hex_cf.Thm_Formalism_MainNotions_N_KHf_fZ_pos


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
variable [hT2Core : Fact ReciprocityTheory.ChartRestriction.T2.Core]
noncomputable section
open Formalism.BasicNotions Classical
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.KBKa
open Module Formalism.WeaklyAdmissibleFiltrations Formalism.MainNotions.N.KHf ReciprocityTheory.Gal Formalism.RepresentationBoundsCohomology.LOC
open Formalism.MainNotions Formalism.MainNotions.N NumberField IsDedekindDomain Formalism.BasicNotions.Loc
variable {D : D7} (i : D.nd.Loc) (dc : TruncatedSeriesCountingIdentities.Decl D i)
variable [TopologicalSpace (FractionRing (D.nd.O i))] [IsTopologicalAddGroup (FractionRing (D.nd.O i))]
  [ContinuousSMul (D.nd.O i) (FractionRing (D.nd.O i))] [IsDiscreteValuationRing (D.nd.O i)]
  (VT VT' : ℕ → Type)
  [∀ w, AddCommGroup (VT w)] [∀ w, Module (D.nd.O i) (VT w)] [∀ w, TopologicalSpace (VT w)]
  [∀ w, IsTopologicalAddGroup (VT w)] [∀ w, ContinuousSMul (D.nd.O i) (VT w)]
  [∀ w, Module (FractionRing (D.nd.O i)) (VT w)] [∀ w, IsScalarTower (D.nd.O i) (FractionRing (D.nd.O i)) (VT w)]
  [∀ w, AddCommGroup (VT' w)] [∀ w, Module (D.nd.O i) (VT' w)] [∀ w, TopologicalSpace (VT' w)]
  [∀ w, IsTopologicalAddGroup (VT' w)] [∀ w, ContinuousSMul (D.nd.O i) (VT' w)]
  [∀ w, Module (FractionRing (D.nd.O i)) (VT' w)] [∀ w, IsScalarTower (D.nd.O i) (FractionRing (D.nd.O i)) (VT' w)]
  (Dat : ∀ w, Formalism.RepresentationBoundsCohomology.LOC.LatData (D.nd.O i) ↥(Γn i dc w) (VT w) (VT' w))
  [∀ w, Module (FractionRing (D.nd.O i)) (ReciprocityTheory.Gal.H1 (Dat w).ρT)]
  [∀ w, IsScalarTower (D.nd.O i) (FractionRing (D.nd.O i)) (ReciprocityTheory.Gal.H1 (Dat w).ρT)]
  [∀ w, Module (FractionRing (D.nd.O i)) (ReciprocityTheory.Gal.H1 (Dat w).ρT')]
  [∀ w, IsScalarTower (D.nd.O i) (FractionRing (D.nd.O i)) (ReciprocityTheory.Gal.H1 (Dat w).ρT')]
namespace Formalism.MainNotions.N.KBKa
theorem _root_.solution (hBK : LargeLevelLemmas.BlochKatoAnnihilators i) (hG : K.SelfGood i) {w : ℕ} (hw : w ∈ K.rowsN i dc)
    (hreal : Formalism.RepresentationBoundsCohomology.FIN.RealLat (Dat w)) (hin : RowIn i dc VT VT' Dat w) :
    Formalism.MainNotions.N.KHf.BKa i dc VT VT' Dat w := by
  have hn := over_of_row i dc hw
  obtain ⟨hK, ht, ht', hcyc, hdr⟩ := hin hn
  have hbk : LargeLevelLemmas.bkAAt (Br.PD D.loc D.nbr i _ hn) (Br.LLw (D.nbr i _ hn)) ↥(OL (D.nbr i _ hn).LL) :=
    hBK _ hn (TruncatedSeriesCountingIdentities.CoefExt.self i _ hn) (hG _ hn)
  intro a
  exact bka_gen (Dat w) (eK (D.nbr i _ hn)) (Br.iota D.nbr i _ hn) (Br.PD D.loc D.nbr i _ hn) hbk hreal (iotaHomeo_rec i dc hn) hK
    ht ht' hcyc hdr (fZ i dc w (Dat w).ρT) (fZ i dc w (Dat w).ρT') (fZ_pos i dc (Dat w).ρT hn)
    (fZ_pos i dc (Dat w).ρT' hn) a
end Formalism.MainNotions.N.KBKa
