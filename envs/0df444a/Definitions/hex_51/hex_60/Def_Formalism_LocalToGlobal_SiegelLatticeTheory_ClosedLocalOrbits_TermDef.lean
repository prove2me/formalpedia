-- Prove2me | Definitions.hex_51.hex_60.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_TermDef
-- name    : Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_TermDef
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-28T05:15:52.475903+00:00
-- url     : https://prove2.me/theorems/51602385-8dd1-4848-a3c2-66f03cbeb17b
-- title:
--   Term Def
-- statement:
--   Definitions and structural lemmas for Term Def, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/TermDef.lean

import Mathlib
import Definitions.hex_de.hex_6a.Def_Formalism_SharpRestriction_CuspSpanNormBounds_FlagEEqHyperbolic
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_17.hex_5b.Thm_Reformulated_AutPerF_AinfInv_liftFracWitt_algebraMap
import Theorems.hex_6e.hex_fa.Thm_Reformulated_AutPerF_Ainf_ofWitt_teichmuller
import Theorems.hex_cd.hex_fd.Thm_Reformulated_AutPerF_Ainf_theta_xi
import Theorems.hex_a8.hex_6a.Thm_Reformulated_AutPerF_Bcris_logTeich_one
import Theorems.hex_b8.hex_3c.Thm_Reformulated_AutPerF_BdRPlus_mapEquiv_apply
import Theorems.hex_ec.hex_21.Thm_Reformulated_AutPerF_BdRPlus_thetaC_wittSection
import Theorems.hex_c9.hex_36.Thm_Reformulated_AutPerF_BdR_map_algebraMap
import Theorems.hex_24.hex_3f.Thm_Reformulated_AutPerF_BdR_map_algebraMap_padic
import Theorems.hex_66.hex_ea.Thm_Reformulated_AutPerF_BdR_map_refl
import Theorems.hex_54.hex_a7.Thm_Reformulated_AutPerF_Bst_frob_algebraMap
import Theorems.hex_4b.hex_33.Thm_Reformulated_AutPerF_Bst_frob_algebraMap_padic
import Theorems.hex_a9.hex_03.Thm_Reformulated_AutPerF_Bst_frob_logFlat
import Theorems.hex_b9.hex_38.Thm_Reformulated_AutPerF_Bst_map_algebraMap
import Theorems.hex_b2.hex_9e.Thm_Reformulated_AutPerF_Bst_map_algebraMap_padic
import Theorems.hex_7c.hex_95.Thm_Reformulated_AutPerF_Bst_map_id
import Theorems.hex_00.hex_38.Thm_Reformulated_AutPerF_Bst_map_logFlat
import Theorems.hex_51.hex_36.Thm_Reformulated_AutPerF_Bst_monodromy_algebraMap
import Theorems.hex_32.hex_c0.Thm_Reformulated_AutPerF_Bst_monodromy_logFlat
import Theorems.hex_2e.hex_0c.Thm_Reformulated_AutPerF_OCK_coe_ofInteger
import Theorems.hex_c4.hex_d8.Thm_Reformulated_AutPerF_awayMap_algebraMap
import Theorems.hex_31.hex_43.Thm_Reformulated_AutPerF_fracWittLift_algebraMap
import Theorems.hex_b5.hex_a0.Thm_Reformulated_AutPerF_thetaC_padicAlgClToBdRPlus
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.FrobeniusOrbits.galEquiv_apply
attribute [local simp] Formalism.GaloisCohomology.scalRep_apply
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] Reformulated.AutPerF.Ainf.ofWitt_teichmuller
attribute [local simp] Reformulated.AutPerF.Ainf.theta_xi
attribute [local simp] Reformulated.AutPerF.AinfInv.liftFracWitt_algebraMap
attribute [local simp] Reformulated.AutPerF.Bcris.logTeich_one
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.BdR.map_refl
attribute [local simp] Reformulated.AutPerF.BdRPlus.mapEquiv_apply
attribute [local simp] Reformulated.AutPerF.BdRPlus.thetaC_wittSection
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.frob_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.map_id
attribute [local simp] Reformulated.AutPerF.Bst.map_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_logFlat
attribute [local simp] Reformulated.AutPerF.OCK.coe_ofInteger
attribute [local simp] Reformulated.AutPerF.awayMap_algebraMap
attribute [local simp] Reformulated.AutPerF.fracWittLift_algebraMap
attribute [local simp] Reformulated.AutPerF.thetaC_padicAlgClToBdRPlus


set_option autoImplicit false
noncomputable section
open scoped Classical
namespace Formalism.L2.SG.TermDef
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat
section Gen
variable {E : Type} [Field E] [NumberField E] [StarRing E] {S : HSpace E} {r : ℕ}
def DCRel (Λ : Submodule (𝓞 E) S.V) {T T' : E} (F : LFlag S r T) (F₁ F₂ : LFlag S r T') : Prop :=
  ∃ n ∈ NLam Λ F, ∃ m ∈ NLam Λ F₁,
    (∀ a, frame F₂ a = n (m (frame F₁ a))) ∧ F₂.zt = n (m F₁.zt)
variable (Λ : Submodule (𝓞 E) S.V) {T T' : E} (F : LFlag S r T) (P : LFlag S r T' → Prop)
abbrev Carrier : Type := {F' : LFlag S r T' // P F'}
def Rel (x y : Carrier P) : Prop := DCRel Λ F x.1 y.1
def TermQ : Type := Quot (Rel Λ F P)
def mk (x : Carrier P) : TermQ Λ F P := Quot.mk _ x
def Rep (t : TermQ Λ F P) (F' : LFlag S r T') : Prop := ∃ h : P F', mk Λ F P ⟨F', h⟩ = t
def Gt (t : TermQ Λ F P) : E := Gval F (Quot.out t).1
def IsRel (K : Type) [Field K] [Algebra K E] (t : TermQ Λ F P) : Prop :=
  ∃ F', Rep Λ F P t F' ∧ Relevant K F.fl F'.fl
def IsGen (g : ℕ) (t : TermQ Λ F P) : Prop := ∃ F', Rep Λ F P t F' ∧ IsGeneric Λ g F F'
def IsFeqF (t : TermQ Λ F P) : Prop :=
  ∃ F', Rep Λ F P t F' ∧ ∃ n ∈ NLam Λ F, ∀ a, n (frame F a) = frame F' a
def AtPt (t : TermQ Λ F P) (w : Point E (r + 1)) : Prop :=
  ∃ F', Rep Λ F P t F' ∧ Gval F F' ≠ 0 ∧ IsInCell (ZhatOM (ZhatL F F')) w
def EqIff : Prop := ∀ x y : Carrier P, mk Λ F P x = mk Λ F P y ↔ Rel Λ F P x y
def Stable : Prop := ∀ (x : Carrier P) (F₂ : LFlag S r T'), DCRel Λ F x.1 F₂ → P F₂
def GFun : Prop := ∀ x y : Carrier P, Rel Λ F P x y → Gval F x.1 = Gval F y.1
def CellFun : Prop := ∀ x y : Carrier P, Rel Λ F P x y → ∀ w : Point E (r + 1),
  (IsInCell (ZhatOM (ZhatL F x.1)) w ↔ IsInCell (ZhatOM (ZhatL F y.1)) w)
def RelFun (K : Type) [Field K] [Algebra K E] : Prop := ∀ x y : Carrier P, Rel Λ F P x y →
  (Relevant K F.fl x.1.fl ↔ Relevant K F.fl y.1.fl)
def GenFun (g : ℕ) : Prop := ∀ x y : Carrier P, Rel Λ F P x y →
  (IsGeneric Λ g F x.1 ↔ IsGeneric Λ g F y.1)
def FeqFFun : Prop := ∀ x y : Carrier P, Rel Λ F P x y →
  ((∃ n ∈ NLam Λ F, ∀ a, n (frame F a) = frame x.1 a) ↔ (∃ n ∈ NLam Λ F, ∀ a, n (frame F a) = frame y.1 a))
variable {Λ F P}
end Gen
section D7
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable (D : D7)
def PD (Λ : Submodule (𝓞 D.host.E) (hS D).V) {T : D.host.E} (F : LFlag (hS D) D.R.rS T) (u' : D.what₂.Word)
    (F' : LFlag (hS D) D.R.rS ((Tu D u' : ℕ) : D.host.E)) : Prop :=
  IsLift Λ F' ∧ IsAdmissible Λ (gS D) F F' ∧ FrameOK D Λ F'
abbrev TermsOf (u' : D.what₂.Word) {T : D.host.E} (F0 : FlagG (VS D) D.R.rS T)
    (Λ : Submodule (𝓞 D.host.E) (VS D).V) : Type :=
  TermQ Λ (lf D F0) (PD D Λ (lf D F0) u')
structure Term (u u' : D.what₂.Word) (F0 : FlagG (VS D) D.R.rS ((Tu D u : ℕ) : D.host.E))
    (what₂ : Finset (Submodule (𝓞 D.host.E) (VS D).V)) where
  lam : Submodule (𝓞 D.host.E) (VS D).V
  mem : lam ∈ what₂
  cls : TermsOf D u' F0 lam
variable {D}
section Attr
variable {u u' : D.what₂.Word} {F0 : FlagG (VS D) D.R.rS ((Tu D u : ℕ) : D.host.E)}
  {what₂ : Finset (Submodule (𝓞 D.host.E) (VS D).V)}
def Term.G (t : Term D u u' F0 what₂) : D.host.E := Gt _ _ _ t.cls
def Term.relevant (t : Term D u u' F0 what₂) : Prop := IsRel _ _ _ D.host.F t.cls
def Term.generic (t : Term D u u' F0 what₂) : Prop := IsGen _ _ _ (gS D) t.cls
def Term.FeqF (t : Term D u u' F0 what₂) : Prop := IsFeqF _ _ _ t.cls
def Term.atPt (t : Term D u u' F0 what₂) (w : Point D.host.E (D.R.rS + 1)) : Prop := AtPt _ _ _ t.cls w
end Attr
variable (D)
def TermEqIff (u u' : D.what₂.Word) : Prop :=
  ∀ (F0 : FlagG (VS D) D.R.rS ((Tu D u : ℕ) : D.host.E)) (Λ : Submodule (𝓞 D.host.E) (VS D).V),
    IsRowLat D F0 Λ → EqIff Λ (lf D F0) (PD D Λ (lf D F0) u')
def TermStable (u u' : D.what₂.Word) : Prop :=
  ∀ (F0 : FlagG (VS D) D.R.rS ((Tu D u : ℕ) : D.host.E)) (Λ : Submodule (𝓞 D.host.E) (VS D).V),
    IsRowLat D F0 Λ → Stable Λ (lf D F0) (PD D Λ (lf D F0) u')
def TermFun (u u' : D.what₂.Word) : Prop :=
  ∀ (F0 : FlagG (VS D) D.R.rS ((Tu D u : ℕ) : D.host.E)) (Λ : Submodule (𝓞 D.host.E) (VS D).V),
    IsRowLat D F0 Λ →
      GFun Λ (lf D F0) (PD D Λ (lf D F0) u') ∧ CellFun Λ (lf D F0) (PD D Λ (lf D F0) u') ∧
      RelFun Λ (lf D F0) (PD D Λ (lf D F0) u') D.host.F ∧
      GenFun Λ (lf D F0) (PD D Λ (lf D F0) u') (gS D) ∧ FeqFFun Λ (lf D F0) (PD D Λ (lf D F0) u')
def TermsAtFinite (u u' : D.what₂.Word) : Prop :=
  (VS D).SigOK →
  ∀ (F0 : FlagG (VS D) D.R.rS ((Tu D u : ℕ) : D.host.E)) (Λ : Submodule (𝓞 D.host.E) (VS D).V),
    IsRowLat D F0 Λ → ∀ w : Point D.host.E (D.R.rS + 1),
      {t : TermsOf D u' F0 Λ | AtPt Λ (lf D F0) (PD D Λ (lf D F0) u') t w}.Finite
variable {D}
def Term.toSig {u u' : D.what₂.Word} {F0 : FlagG (VS D) D.R.rS ((Tu D u : ℕ) : D.host.E)}
    {what₂ : Finset (Submodule (𝓞 D.host.E) (VS D).V)} (t : Term D u u' F0 what₂) :
    Σ Λ : {Λ // Λ ∈ what₂}, TermsOf D u' F0 Λ.1 := ⟨⟨t.lam, t.mem⟩, t.cls⟩
theorem pd_self {u : D.what₂.Word} (F0 : FlagG (VS D) D.R.rS ((Tu D u : ℕ) : D.host.E))
    (Λ : Submodule (𝓞 D.host.E) (VS D).V) (hΛ : IsRowLat D F0 Λ) :
    PD D Λ (lf D F0) u (lf D F0) := by
  obtain ⟨_, hfix, hX⟩ := hΛ
  obtain ⟨_, _, hlift, hconv⟩ := hfix
  unfold PD
  refine ⟨hlift, ?_, ?_⟩
  · unfold IsAdmissible AdmWit
    refine ⟨1, fun a b hab => Matrix.one_apply_ne hab.ne', fun a => Matrix.one_apply_eq a, fun b => ?_⟩
    have h0 : frameAct (frame (lf D F0)) (1 : Matrix (Fin (D.R.rS + 1)) (Fin (D.R.rS + 1)) (𝓞 D.host.E)) b =
        frame (lf D F0) b := by
      unfold frameAct
      rw [Finset.sum_eq_single b]
      · simp
      · intro a _ hab
        simp [Matrix.one_apply_ne hab]
      · intro h
        exact absurd (Finset.mem_univ b) h
    rw [h0, sub_self]
    unfold ModG
    intro P _
    exact zero_mem _
  · unfold FrameOK
    exact ⟨hconv, hX⟩
def idTerm {u : D.what₂.Word} (F0 : FlagG (VS D) D.R.rS ((Tu D u : ℕ) : D.host.E))
    (what₂ : Finset (Submodule (𝓞 D.host.E) (VS D).V)) (hrows : IsRowReps D F0 what₂)
    (Λ : Submodule (𝓞 D.host.E) (VS D).V) (hΛ : Λ ∈ what₂) : Term D u u F0 what₂ :=
  ⟨Λ, hΛ, mk _ _ _ ⟨lf D F0, pd_self F0 Λ (hrows.1 Λ hΛ)⟩⟩
def TermFeqFIff (D : D7) (u : D.what₂.Word) : Prop :=
  ∀ (F0 : FlagG (VS D) D.R.rS ((Tu D u : ℕ) : D.host.E)) (Λ : Submodule (𝓞 D.host.E) (VS D).V)
    (hΛ : IsRowLat D F0 Λ) (t : TermsOf D u F0 Λ),
      IsFeqF Λ (lf D F0) (PD D Λ (lf D F0) u) t ↔ t = mk _ _ _ ⟨lf D F0, pd_self F0 Λ hΛ⟩
end D7
end Formalism.L2.SG.TermDef


