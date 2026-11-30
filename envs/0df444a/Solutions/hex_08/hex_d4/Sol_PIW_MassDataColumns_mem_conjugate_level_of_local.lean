-- Prove2me | solution 1 for PIW.MassDataColumns.mem_conjugate_level_of_local
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T14:20:14.721194+00:00
-- url     : https://prove2.me/submissions/5e876ce1-c55d-443b-b79d-5fda8a26a440

import Definitions.hex_1d.hex_0c.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeColumns_LevelComponentsSurjective
import Definitions.hex_c6.hex_18.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeColumns_LocRed
import Definitions.hex_e8.hex_14.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeColumns_IdxGroup
import Definitions.hex_11.hex_5a.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalVolumeIndices_LocKMem
import Definitions.hex_a3.hex_70.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalVolumeIndices_CstNatCastApply
import Definitions.hex_1b.hex_96.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeColumns_PrincipalCongruenceLeLevel
import Theorems.hex_58.hex_a0.Thm_Formalism_MainNotions_G_HEv_ne_zero
import Theorems.hex_df.hex_10.Thm_PI_MassDataKppVolLemmas_Bridge_mem_Kf_iff
import Theorems.hex_3c.hex_36.Thm_PI_MassDataKppVolLemmas_Bridge_tf_surjective
import Theorems.hex_5d.hex_58.Thm_PI_MassDataKppVolLemmas_Comp_chi_idem
import Theorems.hex_89.hex_be.Thm_PI_MassDataKppVolLemmas_Comp_chi_int
import Theorems.hex_be.hex_be.Thm_PI_MassDataKppVolLemmas_Comp_chi_orth
import Theorems.hex_85.hex_c4.Thm_PI_MassDataKppVolLemmas_Comp_sep
import Theorems.hex_20.hex_3c.Thm_PI_MassDataKppVolLemmas_Cst_gc
import Theorems.hex_a9.hex_7e.Thm_PI_MassDataKppVolLemmas_Cst_int
import Theorems.hex_c5.hex_e7.Thm_PI_MassDataKppVolLemmas_LocB_K2set
import Theorems.hex_53.hex_9d.Thm_PI_MassDataKppVolLemmas_LocK_mem


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PIW PIW.MassDataColumns
open Formalism.BasicNotions Formalism.L2.SG.HidaSetting Formalism.L2.SG.AdBridge Formalism.L2.SG.TypedSets Formalism.L2.SG.Measures Formalism.L2.SG.Sub
  Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes NumberField IsDedekindDomain
open scoped TensorProduct Matrix
variable {D : D7}
namespace PIW.MassDataColumns
theorem _root_.solution (X : HidaSetting D) (hb : AdBridgeIso X.B.I) (hK : X.LevelSubgroupCharacter) (hL : X.LevelSubgroupNormalized)
    (u : D.what₂.Word) (z : HA (Af X.B.I.F) X.B.I.cm.sig X.B.I.J)
    (hz : z ∈ Kf X.B.I.cm.sig X.B.I.J (X.B.I.L : Set (Fin X.B.I.n → X.B.I.E)))
    (hloc : ∀ p : TypX X, ∃ k ∈ X.K2, PI.MassDataKppVolLemmas.piV X.B.I p.1 (finHA X hb k) =
      PI.MassDataKppVolLemmas.piV X.B.I p.1 ((finHA X hb (X.xu u))⁻¹ * z * finHA X hb (X.xu u))) :
    z ∈ K2u X hb u := by
  classical
  have ha : finHA X hb (X.xu u) ∈ Kf X.B.I.cm.sig X.B.I.J (X.B.I.L : Set (Fin X.B.I.n → X.B.I.E)) :=
    (PI.MassDataKppVolLemmas.Bridge_mem_Kf_iff X.B.I hb (X.xu u)).2 (X.xu_K u)
  obtain ⟨y, hy⟩ := PI.MassDataKppVolLemmas.Bridge_tf_surjective X.B.I hb
    ((finHA X hb (X.xu u))⁻¹ * z * finHA X hb (X.xu u))
  have hyK : y ∈ X.B.I.Kset := by
    rw [← PI.MassDataKppVolLemmas.Bridge_mem_Kf_iff X.B.I hb, hy]
    exact mul_mem (mul_mem (inv_mem ha) hz) ha
  have hgc := PI.MassDataKppVolLemmas.Cst_gc X.B.I (D.host.g 0) (D.host.g 1) (D.host.g_prime 0).ne_zero
    (D.host.g_prime 1).ne_zero
  rw [← X.g_eq] at hgc
  have hy2 : y ∈ X.K2 := by
    refine PI.MassDataKppVolLemmas.LocK_mem X.B.I X.K2 hK.1 hK.2.1 X.B.g (fun x hx => (hL.1 x hx).1) Finset.univ
      (fun p : TypX X => PI.MassDataKppVolLemmas.chi X.B.I p.1) (fun p => PI.MassDataKppVolLemmas.Comp_chi_idem X.B.I p.1)
      (fun p q hpq => PI.MassDataKppVolLemmas.Comp_chi_orth X.B.I p.1 q.1 fun h => hpq (Subtype.ext h))
      (PI.MassDataKppVolLemmas.cElt X.B.I (D.host.g 0) (D.host.g 1)) (PI.MassDataKppVolLemmas.Cst_int X.B.I _ _) hgc y hyK ?_
    intro p _
    obtain ⟨k, hk, hkz⟩ := hloc p
    rw [PI.MassDataKppVolLemmas.Comp_sep X.B.I hb p.1 y k (by rw [hy]; exact hkz.symm)]
    exact PI.MassDataKppVolLemmas.LocB_K2set X.B.I _ _ _ _ _ (PI.MassDataKppVolLemmas.Comp_chi_idem X.B.I p.1)
      (PI.MassDataKppVolLemmas.Comp_chi_int X.B.I p.1) k hk
  rw [mem_conjugate_level_iff]
  refine ⟨y, hy2, ?_⟩
  have e : finHA X hb y = (finHA X hb (X.xu u))⁻¹ * z * finHA X hb (X.xu u) := hy
  rw [e]
  group
end PIW.MassDataColumns
