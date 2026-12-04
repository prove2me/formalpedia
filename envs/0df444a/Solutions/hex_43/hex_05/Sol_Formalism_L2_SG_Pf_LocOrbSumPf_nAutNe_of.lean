-- Prove2me | solution 1 for Formalism.L2.SG.Pf.LocOrbSumPf.nAutNe_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T06:22:34.088929+00:00
-- url     : https://prove2.me/submissions/843cdb04-b2cb-4772-84c9-210ee76037c6

import Definitions.hex_a5.hex_78.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_LocOrbSumPf
import Definitions.hex_8d.hex_9a.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_LocOrbSumGlue
import Theorems.hex_d9.hex_08.Thm_Formalism_DoubleCosetMeasures_Final_isoFinite
import Theorems.hex_76.hex_8a.Thm_Formalism_DoubleCosetMeasures_P_isoFinite
import Theorems.hex_e2.hex_e2.Thm_Formalism_FourierDecayAlt_P_A5x3_finite_quot
import Theorems.hex_fd.hex_46.Thm_Formalism_FourierDecayAlt_P_AdicNeighbourhood_finite_quot
import Theorems.hex_9f.hex_4c.Thm_Formalism_MainNotions_LocalModelPeriodLattices_datum_of_OK
import Theorems.hex_97.hex_7f.Thm_P2M_Formalism_BasicNotions_Examples__LocF_finite_quot_bc450d17568e


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.LocOrbSumPf
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.LocalSplitGroups Formalism.L2.SG.TermDef Formalism.L2.SG.DataCut MeasureTheory
open Formalism.L2.SG.LsDatumB
open Classical ValuativeRel
variable {D : Formalism.BasicNotions.D7}
namespace Formalism.L2.SG.Pf.LocOrbSumPf
theorem _root_.solution (M : ∀ p : PlF D, Loc.Model (D.s.atP p).Fp (D.s.atP p).Ep) (p : PlF D) (hOK : (M p).OK) :
    NAutNe M p := by
  intro c
  haveI := Formalism.MainNotions.LocalModelPeriodLattices.top_of_OK (M p) hOK
  have hD := Formalism.MainNotions.LocalModelPeriodLattices.datum_of_OK (M p) hOK
  have hI : Formalism.DoubleCosetMeasures.IsInt (M p).R ((Quotient.out c).Z.map (M p).R.subtype) := fun i j => ((Quotient.out c).Z i j).2
  have hfin := (Formalism.DoubleCosetMeasures.Final.isoFinite _ (M p).R (Formalism.FourierDecayAlt.P.A5x3.finite_quot hD) _ _ hI (Quotient.out c).unit).2
    ((M p).Cok (Quotient.out c)) ((M p).eCls (Quotient.out c)) (Formalism.MainNotions.LocalOrbitGerms.Cls.lamK (M p) (Quotient.out c))
  haveI : Finite ((M p).Iso (Quotient.out c) (Quotient.out c)) :=
    (Equiv.finite_iff (Formalism.MainNotions.LocalOrbitGerms.Cls.isoEquiv (M p) (Quotient.out c) (Quotient.out c))).2 hfin.to_subtype
  haveI : Nonempty ((M p).Iso (Quotient.out c) (Quotient.out c)) := ⟨⟨LinearEquiv.refl _ _, rfl, fun _ => rfl⟩⟩
  exact Nat.card_pos.ne'
end Formalism.L2.SG.Pf.LocOrbSumPf
