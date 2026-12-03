-- Prove2me | Definitions.hex_a3.hex_05.Def_Formalism_LocalToGlobal_IndefiniteReal_Bridge
-- name    : Formalism_LocalToGlobal_IndefiniteReal_Bridge
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-03T07:08:35.48491+00:00
-- url     : https://prove2.me/theorems/a30585ad-f806-5f30-a8bd-b99c0b538c90
-- title:
--   Bridge
-- statement:
--   Definitions and structural lemmas for Bridge, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/Bridge.lean

import Mathlib
import Definitions.hex_dd.hex_d9.Def_Formalism_LocalToGlobal_Divisibility_LiftLat
import Definitions.hex_6e.hex_d9.Def_Formalism_LocalToGlobal_BesselHermitianTheta_IsAutFunDef
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_a1.hex_e4.Thm_Formalism_L2_Host_algC_coe
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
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
import Theorems.hex_87.hex_ea.Thm_Reformulated_AutPerF_PFlat_coe_smul
import Theorems.hex_c4.hex_d8.Thm_Reformulated_AutPerF_awayMap_algebraMap
import Theorems.hex_31.hex_43.Thm_Reformulated_AutPerF_fracWittLift_algebraMap
import Theorems.hex_e3.hex_90.Thm_Reformulated_AutPerF_tateModule_coe_smul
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
attribute [local simp] Formalism.H.dualEquiv_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.HC.HostRaw.jOf_coe
attribute [local simp] Formalism.L2.Host.algC_coe
attribute [local simp] Formalism.L2.Host.jOf_coe
attribute [local simp] Formalism.L2.Host.restr_apply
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
open NumberField
noncomputable section
namespace Formalism.IndefR.Bridge
open Formalism.L2.DIV
section Generic
variable {G Γ : Type} [Group G] [Group Γ] (ι : Γ →* G)
variable {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℂ W]
def AdForms (ρ : Γ →* Module.End ℂ W) (J : Subgroup G) (χ : J →* ℂˣ) : Submodule ℂ (G → W) where
  carrier := {F | ∀ (γ : Γ) (h : G) (k : J), F (ι γ * h * k) = (χ k : ℂ) • ρ γ (F h)}
  add_mem' := by
    intro F F' hF hF' γ h k
    simp only [Pi.add_apply, hF γ h k, hF' γ h k, map_add, smul_add]
  zero_mem' := by
    intro γ h k
    simp
  smul_mem' := by
    intro a F hF γ h k
    simp only [Pi.smul_apply, hF γ h k, map_smul]
    rw [smul_comm]
def stab (J : Subgroup G) (y : G) : Subgroup Γ := J.comap ((MulAut.conj y⁻¹).toMonoidHom.comp ι)
theorem mem_stab {J : Subgroup G} {y : G} {γ : Γ} : γ ∈ stab ι J y ↔ y⁻¹ * ι γ * y ∈ J := by
  simp [stab, MulAut.conj_apply]
def stabK {J : Subgroup G} {y : G} (γ : stab ι J y) : J :=
  ⟨(y⁻¹ * ι (γ : Γ) * y)⁻¹, J.inv_mem ((mem_stab ι).1 γ.2)⟩
def IsReps (J : Subgroup G) {I : Type} (y : I → G) : Prop :=
  ∀ h : G, ∃! i : I, ∃ (γ : Γ) (k : J), h = ι γ * y i * k
def adInner (J : Subgroup G) {I : Type} [Fintype I] (y : I → G) (F F' : G → W) : ℂ :=
  ∑ i, ((Nat.card (stab ι J (y i)) : ℂ))⁻¹ * inner ℂ (F (y i)) (F' (y i))
def g0Act {Q : Subgroup G} (ch : Q →* ℂˣ) (κ : Q) (F : G → W) : G → W :=
  fun h => (((ch κ)⁻¹ : ℂˣ) : ℂ) • F (h * (κ : G))
def dcOp (A : Finset G) (F : G → W) : G → W := fun h => ∑ a ∈ A, F (h * a)
def IsDC (J : Subgroup G) (x : G) (A : Finset G) : Prop :=
  (∀ a ∈ A, ∃ k₁ k₂ : J, a = (k₁ : G) * x * k₂) ∧
    ∀ g : G, (∃ k₁ k₂ : J, g = (k₁ : G) * x * k₂) → ∃! a, a ∈ A ∧ a⁻¹ * g ∈ J
end Generic
section Pres
variable {G Γ : Type} [Group G] [Group Γ] (ι : Γ →* G)
variable {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℂ W]
variable {K : Type} [Field K] [NumberField K] [StarRing K]
structure ClassPres (S : CSD K) (σ : K →+* ℂ) (ρ : Γ →* Module.End ℂ W) (J : Subgroup G) (χ : J →* ℂˣ) where

  y : S.Cl → G
  reps : IsReps ι J y

  stabI : ∀ c, S.Gam c ≃* stab ι J (y c)

  coef : S.V →ₛₗ[σ] W
  coef_li : LinearIndependent ℂ fun i => coef (S.bV i)
  coef_span : Submodule.span ℂ (Set.range fun i => coef (S.bV i)) = ⊤

  coef_pair : ∀ x x' : S.V, inner ℂ (coef x) (coef x') = σ (S.pair x x')

  coef_act : ∀ c (g : S.Gam c) (x : S.V),
    coef (S.ρ c g x) = (χ (stabK ι (stabI c g)) : ℂ) • ρ (stabI c g : Γ) (coef x)
namespace ClassPres
variable {ι} {S : CSD K} {σ : K →+* ℂ} {ρ : Γ →* Module.End ℂ W} {J : Subgroup G} {χ : J →* ℂˣ}
  (P : ClassPres ι S σ ρ J χ)
def decC (h : G) : S.Cl := (P.reps h).exists.choose
def decG (h : G) : Γ := (P.reps h).exists.choose_spec.choose
def decK (h : G) : J := (P.reps h).exists.choose_spec.choose_spec.choose
def ext (f : S.Cl → S.V) : G → W :=
  fun h => (χ (P.decK h) : ℂ) • ρ (P.decG h) (P.coef (f (P.decC h)))
def extL : S.Forms →ₛₗ[σ] (G → W) where
  toFun f := P.ext f
  map_add' := by
    intro f f'
    funext h
    simp only [ext, Submodule.coe_add, Pi.add_apply, map_add, smul_add]
  map_smul' := by
    intro a f
    funext h
    simp only [ext, Submodule.coe_smul, Pi.smul_apply, map_smulₛₗ, Pi.smul_apply, RingHom.id_apply]
    rw [smul_comm]
end ClassPres
structure ActTie {S : CSD K} {σ : K →+* ℂ} {ρ : Γ →* Module.End ℂ W} {J : Subgroup G} {χ : J →* ℂˣ}
    (P : ClassPres ι S σ ρ J χ) (Q : Subgroup G) (ch : Q →* ℂˣ) {G0 : Type} [Group G0]
    (act : Representation K G0 S.Forms) where
  red : Q →* G0
  red_surj : Function.Surjective red
  red_ker : ∀ q : Q, red q = 1 ↔ (q : G) ∈ J
  act_eq : ∀ (g : G0) (κ : Q), red κ = g → ∀ f : S.Forms,
    P.ext ((act g f : S.Forms) : S.Cl → S.V) = g0Act ch κ (P.ext (f : S.Cl → S.V))
structure HeckeTie {S : CSD K} {σ : K →+* ℂ} {ρ : Γ →* Module.End ℂ W} {J : Subgroup G} {χ : J →* ℂˣ}
    (P : ClassPres ι S σ ρ J χ) {I : Type} (op : I → Module.End K S.Forms) (inR : I → Prop)
    (isT isLoc : I → G → Prop) where
  hx : I → G
  hA : I → Finset G
  hx_ok : ∀ i, inR i → isT i (hx i)
  hA_loc : ∀ i, inR i → ∀ a ∈ hA i, isLoc i a
  chi_loc : ∀ i, inR i → ∀ k : J, isLoc i k → χ k = 1
  hDC : ∀ i, inR i → IsDC J (hx i) (hA i)
  op_eq : ∀ i, inR i → ∀ f : S.Forms,
    P.ext ((op i f : S.Cl → S.V) : S.Cl → S.V) = dcOp (hA i) (P.ext (f : S.Cl → S.V))
structure CoefDatG (Γ : Type) [Group Γ] where
  W : Type
  [nW : NormedAddCommGroup W]
  [iW : InnerProductSpace ℂ W]
  ρ : Γ →* Module.End ℂ W
attribute [instance] CoefDatG.nW CoefDatG.iW
structure LevDatG (G : Type) [Group G] where
  J : Subgroup G
  χ : J →* ℂˣ
  Q : Subgroup G
  J_le : J ≤ Q
  ch : Q →* ℂˣ
  ch_J : ∀ k : J, ch ⟨k, J_le k.2⟩ = χ k
structure SideEnvG (G Γ : Type) [Group G] [Group Γ] (I : Type) where
  coef : CoefDatG Γ
  lev : LevDatG G
  isT : I → G → Prop
  isLoc : I → G → Prop
structure LevEnvG (G : Type) [Group G] (I : Type) where
  lev : LevDatG G
  isT : I → G → Prop
  isLoc : I → G → Prop
def envOf {G Γ : Type} [Group G] [Group Γ] {I : Type} (c : CoefDatG Γ) (l : LevEnvG G I) : SideEnvG G Γ I :=
  ⟨c, l.lev, l.isT, l.isLoc⟩
structure SideRealG {G Γ : Type} [Group G] [Group Γ] (ι : Γ →* G) {I : Type} (E : SideEnvG G Γ I)
    {K : Type} [Field K] [NumberField K] [StarRing K] (σ : K →+* ℂ) (S : CSD K) {G0 : Type} [Group G0]
    (act : Representation K G0 S.Forms) (op : I → Module.End K S.Forms) (inR : I → Prop) where

  pres : ClassPres ι S σ E.coef.ρ E.lev.J E.lev.χ

  act_tie : ActTie ι pres E.lev.Q E.lev.ch act

  hecke : HeckeTie ι pres op inR E.isT E.isLoc
end Pres
section Theta
open Formalism.L2.Theta
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : Formalism.BasicNotions.D7}
abbrev Gf (V : Formalism.BasicNotions.TH.HSp D) := (finHom V).range
def ratF (V : Formalism.BasicNotions.TH.HSp D) : GQ V →* Gf V := (finHom V).rangeRestrict.comp (GQ V).subtype
end Theta
section Comparison₂
open Formalism.L2.Theta
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable (D : Formalism.BasicNotions.D7) {G : Type} [Group G] [Fintype G]
abbrev CoefDat (V : Formalism.BasicNotions.TH.HSp D) := CoefDatG (GQ V)
abbrev LevDat (V : Formalism.BasicNotions.TH.HSp D) := LevDatG (Gf V)
abbrev SideEnv (V : Formalism.BasicNotions.TH.HSp D) (I : Type) := SideEnvG (Gf V) (GQ V) I
abbrev LevEnv (V : Formalism.BasicNotions.TH.HSp D) (I : Type) := LevEnvG (Gf V) I
abbrev SideReal (V : Formalism.BasicNotions.TH.HSp D) {I : Type} (E : SideEnv D V I) (S : CSD D.what₂.LL)
    (act : Representation D.what₂.LL G S.Forms) (op : I → Module.End D.what₂.LL S.Forms) (deg : I → ℕ) :=
  SideRealG (ratF V) E D.what₂.embLL S act op (fun i => 1 ≤ deg i ∧ deg i ≤ V.rank)
variable {Pl0 T : Type} {m : ℕ}
structure FamReal (A : FamIn D.what₂.LL G Pl0 T m) (cR : CoefDat D D.sp.X') (cL : ∀ i : Fin m, CoefDat D (D.sp.V ((i : ℕ) + 1)))
    (lR : ∀ t, LevEnv D D.sp.X' (A.ok t × ℕ)) (lL : ∀ (i : Fin m) t, LevEnv D (D.sp.V ((i : ℕ) + 1)) (A.ok t × ℕ)) where

  R : ∀ t, SideReal D D.sp.X' (envOf cR (lR t)) (A.MtildeCSD t) (A.leftGroupActionRight t) (A.heckeR t) (fun i => i.2)

  L : ∀ (i : Fin m) t, SideReal D (D.sp.V ((i : ℕ) + 1)) (envOf (cL i) (lL i t)) (A.MtCSD i t) (A.leftGroupActionLift i t) (A.heckeL i t)
    (fun i => i.2)

  rankR : D.sp.X'.rank = A.r + m * A.t

  rankL : ∀ i : Fin m, (D.sp.V ((i : ℕ) + 1)).rank = A.r + A.t
namespace FamReal
variable {D} {A : FamIn D.what₂.LL G Pl0 T m} {cR : CoefDat D D.sp.X'} {cL : ∀ i : Fin m, CoefDat D (D.sp.V ((i : ℕ) + 1))}
  {lR : ∀ t, LevEnv D D.sp.X' (A.ok t × ℕ)} {lL : ∀ (i : Fin m) t, LevEnv D (D.sp.V ((i : ℕ) + 1)) (A.ok t × ℕ)}
  (B : FamReal D A cR cL lR lL)
def jR (t : T) : A.fam.amb.FR t →ₛₗ[D.what₂.embLL] (Gf D.sp.X' → cR.W) := (B.R t).pres.extL
def jL (i : Fin m) (t : T) : A.fam.amb.FL i t →ₛₗ[D.what₂.embLL] (Gf (D.sp.V ((i : ℕ) + 1)) → (cL i).W) :=
  (B.L i t).pres.extL
def imR (t : T) (Z : Submodule D.what₂.LL (A.fam.amb.FR t)) : Submodule ℂ (Gf D.sp.X' → cR.W) :=
  Submodule.span ℂ (B.jR t '' Z)
def imL (i : Fin m) (t : T) (Z : Submodule D.what₂.LL (A.fam.amb.FL i t)) :
    Submodule ℂ (Gf (D.sp.V ((i : ℕ) + 1)) → (cL i).W) :=
  Submodule.span ℂ (B.jL i t '' Z)
def partR (P : Subgroup G) (ψ : P →* D.what₂.LLˣ) (Zs : Formalism.L2.Indef.DefSub A.fam.amb) (t : T) (p : A.fam.base.Ix) :
    Submodule ℂ (Gf D.sp.X' → cR.W) :=
  Submodule.span ℂ ((fun x : Fin ((A.side P ψ Zs).dQ t) → D.what₂.LL => B.jR t ((A.fam.R t).toF (A.fam.lvl P ψ) (Zs.Z t) x)) ''
    ((A.side P ψ Zs).Qp t p : Set _))
def partL (P : Subgroup G) (ψ : P →* D.what₂.LLˣ) (Zs : Formalism.L2.Indef.DefSub A.fam.amb) (i : Fin m) (t : T) (p : A.fam.base.Ix) :
    Submodule ℂ (Gf (D.sp.V ((i : ℕ) + 1)) → (cL i).W) :=
  Submodule.span ℂ ((fun x : Fin ((A.side P ψ Zs).dZ i t) → D.what₂.LL => B.jL i t ((A.fam.L i t).toF (A.fam.lvlA P ψ) (Zs.Zl i t) x)) ''
    ((A.side P ψ Zs).Zp i t p : Set _))
end FamReal
def Realised (A : FamIn D.what₂.LL G Pl0 T m) (cR : CoefDat D D.sp.X') (cL : ∀ i : Fin m, CoefDat D (D.sp.V ((i : ℕ) + 1)))
    (lR : ∀ t, LevEnv D D.sp.X' (A.ok t × ℕ)) (lL : ∀ (i : Fin m) t, LevEnv D (D.sp.V ((i : ℕ) + 1)) (A.ok t × ℕ)) : Prop :=
  Nonempty (FamReal D A cR cL lR lL)
end Comparison₂
section Props
variable {G Γ : Type} [Group G] [Group Γ] {ι : Γ →* G}
variable {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℂ W]
variable {K : Type} [Field K] [NumberField K] [StarRing K]
def ClassPres.ExtMem {S : CSD K} {σ : K →+* ℂ} {ρ : Γ →* Module.End ℂ W} {J : Subgroup G} {χ : J →* ℂˣ}
    (P : ClassPres ι S σ ρ J χ) : Prop :=
  ∀ f : S.Forms, P.ext f ∈ AdForms ι ρ J χ
def ClassPres.ExtBij {S : CSD K} {σ : K →+* ℂ} {ρ : Γ →* Module.End ℂ W} {J : Subgroup G} {χ : J →* ℂˣ}
    (P : ClassPres ι S σ ρ J χ) : Prop :=
  LinearIndependent ℂ (fun i => P.extL (S.basis i)) ∧ Submodule.span ℂ (Set.range P.extL) = AdForms ι ρ J χ
def ClassPres.Isom {S : CSD K} {σ : K →+* ℂ} {ρ : Γ →* Module.End ℂ W} {J : Subgroup G} {χ : J →* ℂˣ}
    (P : ClassPres ι S σ ρ J χ) : Prop :=
  ∀ f f' : S.Forms, adInner ι J P.y (P.ext f) (P.ext f') = σ (S.csum f f')
def AdInnerIndep (ι : Γ →* G) (ρ : Γ →* Module.End ℂ W) (J : Subgroup G) (χ : J →* ℂˣ) : Prop :=
  (∀ γ x x', inner ℂ (ρ γ x) (ρ γ x') = inner ℂ x x') → (∀ k, ‖(χ k : ℂ)‖ = 1) →
    ∀ (I I' : Type) [Fintype I] [Fintype I'] (y : I → G) (y' : I' → G), IsReps ι J y → IsReps ι J y' →
      ∀ F ∈ AdForms ι ρ J χ, ∀ F' ∈ AdForms ι ρ J χ, adInner ι J y F F' = adInner ι J y' F F'
def LiftIndependentAction (ι : Γ →* G) (ρ : Γ →* Module.End ℂ W) (J : Subgroup G) (χ : J →* ℂˣ) {Q : Subgroup G} {G0 : Type}
    [Group G0] (red : Q →* G0) (ch : Q →* ℂˣ) : Prop :=
  ∀ (hJ : J ≤ Q), (∀ q : Q, red q = 1 ↔ (q : G) ∈ J) → (∀ k : J, ch ⟨k, hJ k.2⟩ = χ k) →
    ∀ κ κ' : Q, red κ = red κ' → ∀ F ∈ AdForms ι ρ J χ, ∀ h,
      (((ch κ)⁻¹ : ℂˣ) : ℂ) • F (h * κ) = (((ch κ')⁻¹ : ℂˣ) : ℂ) • F (h * κ')
end Props
end Formalism.IndefR.Bridge


