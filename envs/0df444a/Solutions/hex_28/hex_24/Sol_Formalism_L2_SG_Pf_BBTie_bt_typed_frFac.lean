-- Prove2me | solution 1 for Formalism.L2.SG.Pf.BBTie.bt_typed_frFac
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T17:43:32.899991+00:00
-- url     : https://prove2.me/submissions/856e638f-8761-4eea-9218-df5bbd2bf362

import Mathlib
import Definitions.hex_3d.hex_86.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_TermLoc
import Definitions.hex_74.hex_cf.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_SiegelMassRatios_GramJoint
import Definitions.hex_6f.hex_63.Def_Formalism_LocalRingCardinality_IntCastDvdOfDvdIntegers
import Definitions.hex_81.hex_2e.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_EFSymmCont
import Definitions.hex_62.hex_1a.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_LocalDiscriminantIsUnit
import Theorems.hex_2f.hex_41.Thm_Formalism_L2_SG_Pf_BBTie_latP_span
import Theorems.hex_53.hex_fd.Thm_Formalism_L2_SG_Pf_BBTie_bt_frFac_last
import Theorems.hex_b1.hex_20.Thm_Formalism_L2_SG_Pf_BBTie_bt_latP_XS
import Theorems.hex_80.hex_66.Thm_Formalism_L2_SG_Pf_BBTie_bt_frFac_unitO
import Theorems.hex_73.hex_70.Thm_Formalism_L2_SG_Pf_BBTie_bt_fg_le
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
namespace Formalism.L2.SG.Pf.BBTie
theorem _root_.solution (hE : LocEqC D Z) (hD : LocDiffC D Z) (p : PlF D) {T : ℕ} (F0 : FlagG (VS D) D.R.rS (T : D.host.E))
    (Λ : Submodule (𝓞 D.host.E) (VS D).V) (hΛfg : Λ.FG) (hXL : XLam Λ (lf D F0) = XS D F0)
    (hFC : IsFixedConv Λ (gS D) (lf D F0))
    (hgP : ∀ P : HeightOneSpectrum (𝓞 D.host.E),
      P.asIdeal.comap (algebraMap (𝓞 D.host.F) (𝓞 D.host.E)) = p.asIdeal → (gS D : 𝓞 D.host.E) ∈ P.asIdeal)
    (a : Fin (D.R.rS + 1)) : frFac Z.δ p a ∈ (Z.M p).L.O ∧ ∃ w ∈ (Z.M p).L.O, w * frFac Z.δ p a = 1 := by
  have hXfg : (XLam Λ (lf D F0)).FG := bt_fg_le hΛfg inf_le_left
  have hX : lattice₂ D Z.M p (XLam Λ (lf D F0)) = lattice₂ D Z.M p (Submodule.span (𝓞 D.host.E) (Set.range F0.e)) := by
    refine (hE p _ _ hXfg (Submodule.fg_span (Set.finite_range _))).2 ?_
    intro P hP
    obtain ⟨c, -, hc1, hc⟩ := hFC.1 P
    have hce : (fun a => c a • F0.e a) = F0.e := by
      funext b
      rw [hc1 (hgP P hP) b, one_smul]
    refine hc.trans ?_
    exact congrArg (fun f => (haveI := P.isPrime; Formalism.HermitianLatticesTheory.localization₂ P.asIdeal (Submodule.span (𝓞 D.host.E) (Set.range f)))) hce
  have hspanX : Submodule.span (Z.M p).L.O (Set.range fun a : Fin D.R.rS => frFac Z.δ p a.castSucc • baseChange₂ D p (F0.e a)) =
      Submodule.span (Z.M p).L.O (Set.range fun a : Fin D.R.rS => baseChange₂ D p (F0.e a)) :=
    calc Submodule.span (Z.M p).L.O (Set.range fun a : Fin D.R.rS => frFac Z.δ p a.castSucc • baseChange₂ D p (F0.e a))
        = lattice₂ D Z.M p (XS D F0) := (bt_latP_XS Z p hD F0).symm
      _ = lattice₂ D Z.M p (XLam Λ (lf D F0)) := congrArg (lattice₂ D Z.M p) hXL.symm
      _ = lattice₂ D Z.M p (Submodule.span (𝓞 D.host.E) (Set.range F0.e)) := hX
      _ = Submodule.span (Z.M p).L.O (baseChange₂ D p '' Set.range F0.e) := latP_span Z p _
      _ = _ := congrArg (Submodule.span (Z.M p).L.O) (Set.range_comp _ _).symm
  rcases Fin.eq_castSucc_or_eq_last a with ⟨b, rfl⟩ | rfl
  · exact bt_frFac_unitO Z p F0 hspanX b
  · rw [bt_frFac_last]; exact ⟨Subring.one_mem _, 1, Subring.one_mem _, one_mul 1⟩
end Formalism.L2.SG.Pf.BBTie
