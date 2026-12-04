-- Prove2me | solution 1 for Formalism.IndefR.Eqv.KerDiag.sideYR_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T12:17:22.313283+00:00
-- url     : https://prove2.me/submissions/3e132a93-9350-4f9a-80b2-3d52e9ad5166

import Definitions.hex_3a.hex_2c.Def_Formalism_LocalToGlobal_IndefiniteReal_LevelTypeEquivalence_VecDiagYOf
import Definitions.hex_1d.hex_ca.Def_Formalism_LocalToGlobal_IndefiniteReal_LevelTypeEquivalence_NatCastKPZero
import Definitions.hex_24.hex_37.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_SelfDualLatticeIsSelfDual
import Definitions.hex_3f.hex_c4.Def_Formalism_LocalToGlobal_IndefiniteReal_FockTheta_IoExist
import Definitions.hex_e9.hex_8a.Def_Formalism_LocalToGlobal_IndefiniteReal_LevelTypeEquivalence_IsSelfDualCOfBase
import Theorems.hex_44.hex_d2.Thm_Formalism_IndefR_Eqv_KerDiag_isSelfDualC_of_base
import Theorems.hex_92.hex_0c.Thm_Formalism_IndefR_Eqv_KerDiag_exists_onb
import Theorems.hex_ac.hex_24.Thm_Formalism_IndefR_Fock_IoExist_cart_isCartanInv
import Theorems.hex_55.hex_bd.Thm_UpperTheory_MUQ_mu


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix
open Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR.Datum
open Formalism Formalism.IndefR Formalism.IndefR.Eqv Formalism.IndefR.Eqv.KerDiag
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
open Formalism.IndefR.Links Formalism.IndefR.Links.RealDat
variable {G : Type} [Group G] [Fintype G] {Pl0 T : Type} {A : FamIn D.what₂.LL G Pl0 T D.R.m}
variable {Ks : Type} [Field Ks] [NumberField Ks] [Algebra Ks D.what₂.LL] (R : RealDat D A Ks)
open Classical
namespace Formalism.IndefR.Eqv.KerDiag
theorem _root_.solution (hLev : R.toLevCh.Is A.μ0) (hC : R.IsChain) {t : T} {k : ℕ} (hk : k + 1 < D.R.m)
    (hdisj : Disjoint R.Pg (R.Q t))
    (hsph : Formalism.IndefR.WeilFull.SphInertAtO R.ψ (Yc D k) (Yc D (k + 1))
      (Lift.chrStep (R.toLevCh.mu t) R.eta (k + 1)).1 (Lift.chrStep (R.toLevCh.mu t) R.eta (k + 1)).2 (R.ωY t k))
    (hunr : ∀ e, IsIdemSum e ((R.datYt t k R.triv).Pg ∪ R.Q t) →
      Formalism.IndefR.Fin.UnrOff e (Lift.chrStep (R.toLevCh.mu t) R.eta (k + 1)).1 ∧
        Formalism.IndefR.Fin.UnrOff e (Lift.chrStep (R.toLevCh.mu t) R.eta (k + 1)).2)
    (htG : ∀ PP ∈ (R.datYt t k R.triv).Pg, ∀ e, Formalism.L2.NTheta.IsIdemAt e PP →
      Formalism.IndefR.Fin.TameAt e PP (Lift.chrStep (R.toLevCh.mu t) R.eta (k + 1)).1 (R.chi (k + 1) PP) (-1) ∧
        Formalism.IndefR.Fin.TameAt e PP (Lift.chrStep (R.toLevCh.mu t) R.eta (k + 1)).2 (R.chi (k + 1) PP) (-1))
    (htQ : ∀ PP ∈ R.Q t, ∀ e, Formalism.L2.NTheta.IsIdemAt e PP →
      Formalism.IndefR.Fin.TameAt e PP (Lift.chrStep (R.toLevCh.mu t) R.eta (k + 1)).1 (R.xiR t PP) 1 ∧
        Formalism.IndefR.Fin.TameAt e PP (Lift.chrStep (R.toLevCh.mu t) R.eta (k + 1)).2 (R.xiR t PP) 1) :
    SideYR R t k := by
  obtain ⟨cS, hBS⟩ := hLev.βY k (by omega)
  obtain ⟨cT, hBT⟩ := hLev.βY (k + 1) hk
  choose BS pS hS using fun τ => exists_onb (R.MY k) τ
  choose BT pT hT using fun τ => exists_onb (R.MY (k + 1)) τ
  refine ⟨⟨BS, BT, pS, pT, ?_⟩, hsph, hunr, htG, htQ⟩
  exact
    { cartS := fun τ => Formalism.IndefR.Fock.IoExist.cart_isCartanInv (R.MY k) τ
      cartT := fun τ => Formalism.IndefR.Fock.IoExist.cart_isCartanInv (R.MY (k + 1)) τ
      onbS := hS
      onbT := hT
      frS := hBS.1
      frT := hBT.1
      sdS := isSelfDualC_of_base hBS
      sdT := isSelfDualC_of_base hBT
      disj := hdisj
      vec := hC.vY t k hk }
end Formalism.IndefR.Eqv.KerDiag
