-- Prove2me | solution 1 for Formalism.L2.SG.Pf.BBTie.bt_typed_O
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T17:44:41.906339+00:00
-- url     : https://prove2.me/submissions/40d68c5d-f929-460f-a4c5-70ca6b87e6df

import Mathlib
import Definitions.hex_3d.hex_86.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_TermLoc
import Definitions.hex_74.hex_cf.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_SiegelMassRatios_GramJoint
import Definitions.hex_6f.hex_63.Def_Formalism_LocalRingCardinality_IntCastDvdOfDvdIntegers
import Definitions.hex_81.hex_2e.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_EFSymmCont
import Definitions.hex_62.hex_1a.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_LocalDiscriminantIsUnit
import Theorems.hex_3d.hex_7b.Thm_Formalism_L2_SG_Pf_BBTie_bt_sq_one_mem
import Theorems.hex_2f.hex_41.Thm_Formalism_L2_SG_Pf_BBTie_latP_span
import Theorems.hex_ef.hex_c3.Thm_Formalism_L2_SG_Pf_BBTie_latP_sup
import Theorems.hex_d4.hex_95.Thm_Formalism_L2_SG_Pf_BBTie_bt_span_units
import Theorems.hex_26.hex_0b.Thm_Formalism_L2_SG_Pf_BBTie_bt_span_tri
import Theorems.hex_13.hex_98.Thm_Formalism_L2_SG_Pf_BBTie_bt_span_frame
import Theorems.hex_a1.hex_60.Thm_Formalism_L2_SG_Pf_BBTie_bt_kappa
import Theorems.hex_38.hex_30.Thm_Formalism_L2_SG_Pf_BBTie_bt_typed_sec
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical BigOperators
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.LocalSplitGroups Formalism.L2.SG.TermDef
  Formalism.L2.SG.Saturated Formalism.L2.SG.TermLoc ValuativeRel
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable (D : D7)
variable {D}
open Formalism.L2.SG.Pf.BBTie
variable (Z : LocDat D)
set_option maxHeartbeats 1600000
namespace Formalism.L2.SG.Pf.BBTie
theorem _root_.solution (hD : LocDiffC D Z) (p : PlF D) {T T' : ℕ} (F0 : FlagG (VS D) D.R.rS (T : D.host.E))
    (Λ : Submodule (𝓞 D.host.E) (VS D).V) (F' : LFlag (VS D) D.R.rS (T' : D.host.E)) (Tn T'n : ℕ)
    (hXL : XLam Λ (lf D F0) = XS D F0)
    (sg : Loc.SplitAt (D.s.atP p).Fp (D.s.atP p).Ep (D.s.atP p).cj (Loc.resChar p))
    (hs : (D.s.atP p).split = some sg)
    (hφ : ∀ a, frFac Z.δ p a ∈ (Z.M p).L.O ∧ ∃ w ∈ (Z.M p).L.O, w * frFac Z.δ p a = 1) :
    Submodule.span (Z.M p).L.O (Set.range (locTerm Z p Λ (lf D F0) F' Tn T'n).f ∪
      Set.range fun a => algebraMap (D.s.atP p).Fp (D.s.atP p).Ep ((sg.q : (D.s.atP p).Fp)⁻¹) •
        ((locTerm Z p Λ (lf D F0) F' Tn T'n).f' a - (locTerm Z p Λ (lf D F0) F' Tn T'n).f a)) =
      lattice₂ D Z.M p (Mplus Λ (gS D) (lf D F0) F' (admXi D Λ (lf D F0) F')) := by
  have hu := admissibility_witness_unitriangular Λ (lf D F0) F'
  rw [Submodule.span_union]
  have h1 : Submodule.span (Z.M p).L.O (Set.range (locTerm Z p Λ (lf D F0) F' Tn T'n).f) =
      lattice₂ D Z.M p (XS D F0 ⊔ Submodule.span (𝓞 D.host.E) {F0.z}) :=
    bt_span_frame Z p hD F0 (sgnP D p) (localSign_sq p)
  obtain ⟨hκO, wκ, hwκO, hwκ⟩ := bt_kappa Z p sg hs
  have hU := bt_span_units Z p
    (fun a => sgnP D p a * frFac Z.δ p a * (algebraMap (D.s.atP p).Fp (D.s.atP p).Ep ((sg.q : (D.s.atP p).Fp)⁻¹) *
        (D.s.atP p).ιE ((gS D : ℕ) : D.host.E)))
    (fun a => sgnP D p a * (hφ a).2.choose * wκ)
    (fun a => baseChange₂ D p (frameAct (fun c => ((gS D : D.host.E))⁻¹ •
          (frame F' c - frameAct (frame (lf D F0)) (admXi D Λ (lf D F0) F') c)) (admXi D Λ (lf D F0) F')⁻¹ a))
    (fun a => Subring.mul_mem _ (Subring.mul_mem _ (bt_sq_one_mem Z p (localSign_sq p a)) (hφ a).1) hκO)
    (fun a => Subring.mul_mem _ (Subring.mul_mem _ (bt_sq_one_mem Z p (localSign_sq p a)) (hφ a).2.choose_spec.1) hwκO)
    (fun a => by
      have h3 := (hφ a).2.choose_spec.2
      have h4 := localSign_sq p a
      calc sgnP D p a * (hφ a).2.choose * wκ * (sgnP D p a * frFac Z.δ p a *
            (algebraMap (D.s.atP p).Fp (D.s.atP p).Ep ((sg.q : (D.s.atP p).Fp)⁻¹) * (D.s.atP p).ιE ((gS D : ℕ) : D.host.E)))
          = (sgnP D p a * sgnP D p a) * ((hφ a).2.choose * frFac Z.δ p a) * (wκ *
            (algebraMap (D.s.atP p).Fp (D.s.atP p).Ep ((sg.q : (D.s.atP p).Fp)⁻¹) * (D.s.atP p).ιE ((gS D : ℕ) : D.host.E))) := by
            ring
        _ = 1 := by rw [h4, h3, hwκ]; ring)
  have h4 := bt_span_tri Z p (fun _ => (1 : (D.s.atP p).Ep))
    (fun c b _ => ⟨1, Subring.one_mem _, by ring⟩)
    (fun c => ((gS D : D.host.E))⁻¹ • (frame F' c - frameAct (frame (lf D F0)) (admXi D Λ (lf D F0) F') c))
    (admXi D Λ (lf D F0) F') hu.1 hu.2
  have h2 : Submodule.span (Z.M p).L.O (Set.range fun a =>
      algebraMap (D.s.atP p).Fp (D.s.atP p).Ep ((sg.q : (D.s.atP p).Fp)⁻¹) •
        ((locTerm Z p Λ (lf D F0) F' Tn T'n).f' a - (locTerm Z p Λ (lf D F0) F' Tn T'n).f a)) =
      lattice₂ D Z.M p (Submodule.span (𝓞 D.host.E) (Set.range fun c => ((gS D : D.host.E))⁻¹ •
          (frame F' c - frameAct (frame (lf D F0)) (admXi D Λ (lf D F0) F') c))) := by
    refine (congrArg (fun f => Submodule.span (Z.M p).L.O (Set.range f))
      (funext (bt_typed_sec Z p F0 Λ F' Tn T'n sg hs))).trans ?_
    refine hU.trans ?_
    have e1 : (fun a => baseChange₂ D p (frameAct (fun c => ((gS D : D.host.E))⁻¹ •
          (frame F' c - frameAct (frame (lf D F0)) (admXi D Λ (lf D F0) F') c)) (admXi D Λ (lf D F0) F')⁻¹ a)) =
        fun a => (1 : (D.s.atP p).Ep) • baseChange₂ D p (frameAct (fun c => ((gS D : D.host.E))⁻¹ •
          (frame F' c - frameAct (frame (lf D F0)) (admXi D Λ (lf D F0) F') c)) (admXi D Λ (lf D F0) F')⁻¹ a) := by
      funext a; rw [one_smul]
    have e2 : (fun a => (1 : (D.s.atP p).Ep) • baseChange₂ D p (((gS D : D.host.E))⁻¹ •
          (frame F' a - frameAct (frame (lf D F0)) (admXi D Λ (lf D F0) F') a))) =
        baseChange₂ D p ∘ (fun c => ((gS D : D.host.E))⁻¹ •
          (frame F' c - frameAct (frame (lf D F0)) (admXi D Λ (lf D F0) F') c)) := by
      funext a; rw [one_smul]; rfl
    refine (congrArg (fun f => Submodule.span (Z.M p).L.O (Set.range f)) e1).trans ?_
    refine h4.trans ?_
    refine (congrArg (fun f => Submodule.span (Z.M p).L.O (Set.range f)) e2).trans ?_
    rw [Set.range_comp, ← latP_span]
  have h5 : lattice₂ D Z.M p (Mplus Λ (gS D) (lf D F0) F' (admXi D Λ (lf D F0) F')) =
      lattice₂ D Z.M p (XS D F0 ⊔ Submodule.span (𝓞 D.host.E) {F0.z}) ⊔
        lattice₂ D Z.M p (Submodule.span (𝓞 D.host.E) (Set.range fun c => ((gS D : D.host.E))⁻¹ •
          (frame F' c - frameAct (frame (lf D F0)) (admXi D Λ (lf D F0) F') c))) := by
    rw [← latP_sup, ← hXL, Mplus, Submodule.span_union, Submodule.span_union, Submodule.span_eq]
  rw [h1, h2, h5]
end Formalism.L2.SG.Pf.BBTie
