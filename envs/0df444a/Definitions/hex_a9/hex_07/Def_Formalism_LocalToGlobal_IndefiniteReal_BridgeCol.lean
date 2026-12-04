-- Prove2me | Definitions.hex_a9.hex_07.Def_Formalism_LocalToGlobal_IndefiniteReal_BridgeCol
-- name    : Formalism_LocalToGlobal_IndefiniteReal_BridgeCol
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-04T02:28:17.267514+00:00
-- url     : https://prove2.me/theorems/a9078ad0-0f8d-5b56-ab3f-e9fb4b5f96c2
-- title:
--   Bridge Col
-- statement:
--   Definitions and structural lemmas for Bridge Col, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/BridgeCol.lean

import Definitions.hex_a8.hex_9c.Def_Formalism_LocalToGlobal_IndefiniteReal_BridgeLemmas
import Definitions.hex_ba.hex_01.Def_Formalism_LocalToGlobal_Columns_RhoEqOfSmulEq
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
open Formalism.L2.DIV Formalism.L2.Col
structure AdPts {K : Type} [Field K] [NumberField K] [StarRing K] (S : GSD K) {G Γ : Type} [Group G] [Group Γ]
    (ι : Γ →* G) (J : Subgroup G) where
  K1 : Subgroup G
  principal_congruence_le : K1 ≤ J
  q : G → S.D
  gl : Γ × J →* S.G
  gl_surj : Function.Surjective gl
  gl_ker : ∀ (γ : Γ) (k : J), gl (γ, k) = 1 ↔ γ = 1 ∧ (k : G) ∈ K1
  q_surj : Function.Surjective q
  q_eqv : ∀ (γ : Γ) (k : J) (x : G), q (ι γ * x * (k : G)⁻¹) = gl (γ, k) • q x
  q_fib : ∀ x x' : G, q x = q x' ↔ ∃ k1 ∈ K1, x' = x * k1
section Stab
variable {G Γ : Type} [Group G] [Group Γ] {ι : Γ →* G} {J : Subgroup G}
def stabJ {y : G} (γ : stab ι J y) : J := ⟨y⁻¹ * ι (γ : Γ) * y, (mem_stab ι).1 γ.2⟩
theorem stabK_eq_inv {y : G} (γ : stab ι J y) : stabK ι γ = (stabJ γ)⁻¹ := rfl
def stabHom (y : G) : stab ι J y →* Γ × J where
  toFun γ := ((γ : Γ), stabJ γ)
  map_one' := Prod.ext rfl (Subtype.ext (by simp [stabJ]))
  map_mul' a b := Prod.ext rfl (Subtype.ext (by
    show y⁻¹ * ι ((a : Γ) * (b : Γ)) * y = (y⁻¹ * ι (a : Γ) * y) * (y⁻¹ * ι (b : Γ) * y)
    rw [map_mul]; group))
end Stab
namespace AdPts
variable {K : Type} [Field K] [NumberField K] [StarRing K] {S : GSD K} {G Γ : Type} [Group G] [Group Γ]
  {ι : Γ →* G} {J : Subgroup G} (A : AdPts S ι J)
theorem q_mul (γ : Γ) (x : G) (k : J) : A.q (ι γ * x * (k : G)) = A.gl (γ, k⁻¹) • A.q x := by
  have h := A.q_eqv γ k⁻¹ x
  simpa using h
def y (c : S.Cl) : G := Function.surjInv A.q_surj (S.outSec.rep c)
theorem q_y (c : S.Cl) : A.q (A.y c) = S.outSec.rep c := Function.surjInv_eq A.q_surj _
theorem isReps : IsReps ι J A.y := by
  intro h
  refine ⟨S.cls (A.q h), ?_, ?_⟩
  · obtain ⟨g, hg⟩ := S.outSec.exists_mv (A.q h)
    obtain ⟨⟨γ, k⟩, rfl⟩ := A.gl_surj g
    rw [← A.q_y, ← A.q_eqv] at hg
    obtain ⟨k1, hk1, e⟩ := (A.q_fib _ _).1 hg
    refine ⟨γ, k⁻¹ * ⟨k1, A.principal_congruence_le hk1⟩, e.trans ?_⟩
    simp [mul_assoc]
  · rintro c ⟨γ, k, rfl⟩
    rw [A.q_mul, S.cls_smul, A.q_y, S.outSec.spec]
def toStab (c : S.Cl) : stab ι J (A.y c) →* MulAction.stabilizer S.G (S.outSec.rep c) :=
  (A.gl.comp (stabHom (A.y c))).codRestrict _ (fun γ => by
    rw [MulAction.mem_stabilizer_iff]
    show A.gl ((γ : Γ), stabJ γ) • S.outSec.rep c = S.outSec.rep c
    rw [← A.q_y, ← A.q_eqv]
    congr 1
    show ι (γ : Γ) * A.y c * ((A.y c)⁻¹ * ι (γ : Γ) * A.y c)⁻¹ = A.y c
    group)
theorem toStab_coe (c : S.Cl) (γ : stab ι J (A.y c)) :
    ((A.toStab c γ : MulAction.stabilizer S.G (S.outSec.rep c)) : S.G) = A.gl ((γ : Γ), stabJ γ) := rfl
theorem toStab_bij (c : S.Cl) : Function.Bijective (A.toStab c) := by
  constructor
  · refine (injective_iff_map_eq_one _).2 fun γ hγ => ?_
    have h1 : A.gl ((γ : Γ), stabJ γ) = 1 := by
      rw [← A.toStab_coe, hγ]
      rfl
    exact Subtype.ext ((A.gl_ker _ _).1 h1).1
  · intro g
    obtain ⟨⟨γ, k⟩, hg⟩ := A.gl_surj g
    have hfix : A.gl (γ, k) • S.outSec.rep c = S.outSec.rep c := by
      rw [hg]
      exact g.2
    rw [← A.q_y, ← A.q_eqv] at hfix
    obtain ⟨k1, hk1, e⟩ := (A.q_fib _ _).1 hfix.symm
    have hmem : (A.y c)⁻¹ * ι γ * A.y c = k1 * (k : G) := by
      calc (A.y c)⁻¹ * ι γ * A.y c = (A.y c)⁻¹ * (ι γ * A.y c * (k : G)⁻¹) * k := by group
        _ = k1 * (k : G) := by rw [e]; group
    have hs : γ ∈ stab ι J (A.y c) := by
      rw [mem_stab, hmem]
      exact J.mul_mem (A.principal_congruence_le hk1) k.2
    refine ⟨⟨γ, hs⟩, Subtype.ext ?_⟩
    rw [toStab_coe, ← hg]
    have hJ : (stabJ (⟨γ, hs⟩ : stab ι J (A.y c)) : J) = ⟨k1, A.principal_congruence_le hk1⟩ * k := Subtype.ext hmem
    have h1 : A.gl ((1 : Γ), (⟨k1, A.principal_congruence_le hk1⟩ : J)) = 1 := (A.gl_ker _ _).2 ⟨rfl, hk1⟩
    have e2 : ((γ, stabJ (⟨γ, hs⟩ : stab ι J (A.y c))) : Γ × J) = ((1 : Γ), (⟨k1, A.principal_congruence_le hk1⟩ : J)) * (γ, k) := by
      rw [hJ]
      exact Prod.ext (one_mul γ).symm rfl
    rw [e2, map_mul, h1, one_mul]
def stabEquiv (c : S.Cl) : stab ι J (A.y c) ≃* MulAction.stabilizer S.G (S.outSec.rep c) :=
  MulEquiv.ofBijective (A.toStab c) (A.toStab_bij c)
end AdPts
variable {K : Type} [Field K] [NumberField K] [StarRing K]
def classPresOf {S : GSD K} {G Γ : Type} [Group G] [Group Γ] {ι : Γ →* G} {J : Subgroup G} (A : AdPts S ι J) (h : S.Ok)
    {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℂ W] (σ : K →+* ℂ) (ρ : Γ →* Module.End ℂ W) (χ : J →* ℂˣ)
    (coef : S.V →ₛₗ[σ] W) (hli : LinearIndependent ℂ fun i => coef (S.bV i))
    (hspan : Submodule.span ℂ (Set.range fun i => coef (S.bV i)) = ⊤)
    (hpair : ∀ x x', inner ℂ (coef x) (coef x') = σ (S.pair x x')) (_hK1 : ∀ k : J, (k : G) ∈ A.K1 → χ k = 1)
    (hgl : ∀ (γ : Γ) (k : J) (v : S.V), coef (S.ρ (A.gl (γ, k)) v) = ((χ k)⁻¹ : ℂˣ) • ρ γ (coef v)) :
    ClassPres ι (S.toCSD h) σ ρ J χ where
  y := A.y
  reps := A.isReps
  stabI c := (A.stabEquiv c).symm
  coef := coef
  coef_li := hli
  coef_span := hspan
  coef_pair := hpair
  coef_act := by
    intro c g x
    obtain ⟨γ, rfl⟩ := (A.stabEquiv c).surjective g
    show coef (S.ρ ((A.stabEquiv c γ : MulAction.stabilizer S.G (S.outSec.rep c)) : S.G) x) =
      (χ (stabK ι ((A.stabEquiv c).symm (A.stabEquiv c γ))) : ℂ) • ρ (((A.stabEquiv c).symm (A.stabEquiv c γ)) : Γ) (coef x)
    rw [MulEquiv.symm_apply_apply]
    have e1 : ((A.stabEquiv c γ : MulAction.stabilizer S.G (S.outSec.rep c)) : S.G) = A.gl ((γ : Γ), stabJ γ) := rfl
    rw [e1, hgl, Units.smul_def, stabK_eq_inv, map_inv]
namespace ClassPres
variable {G Γ : Type} [Group G] [Group Γ] {ι : Γ →* G}
variable {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℂ W]
variable {S : CSD K} {σ : K →+* ℂ} {ρ : Γ →* Module.End ℂ W} {J : Subgroup G} {χ : J →* ℂˣ}
variable {G' Γ' : Type} [Group G'] [Group Γ'] {ι' : Γ' →* G'} {ρ' : Γ' →* Module.End ℂ W} {J' : Subgroup G'}
  {χ' : J' →* ℂˣ}
theorem mem_stab_transport (eG : G ≃* G') (eΓ : Γ ≃* Γ') (hι : ∀ γ, ι' (eΓ γ) = eG (ι γ))
    (hJ : ∀ x, x ∈ J' ↔ eG.symm x ∈ J) (y : G) (γ : Γ) : eΓ γ ∈ stab ι' J' (eG y) ↔ γ ∈ stab ι J y := by
  rw [mem_stab, mem_stab, hJ, hι]
  simp only [map_mul, map_inv, MulEquiv.symm_apply_apply]
def stabTransport (eG : G ≃* G') (eΓ : Γ ≃* Γ') (hι : ∀ γ, ι' (eΓ γ) = eG (ι γ))
    (hJ : ∀ x, x ∈ J' ↔ eG.symm x ∈ J) (y : G) : stab ι J y ≃* stab ι' J' (eG y) where
  toFun γ := ⟨eΓ γ, (mem_stab_transport eG eΓ hι hJ y γ).2 γ.2⟩
  invFun γ' := ⟨eΓ.symm γ', (mem_stab_transport eG eΓ hι hJ y _).1 (by rw [MulEquiv.apply_symm_apply]; exact γ'.2)⟩
  left_inv γ := Subtype.ext (eΓ.symm_apply_apply _)
  right_inv γ' := Subtype.ext (eΓ.apply_symm_apply _)
  map_mul' a b := Subtype.ext (map_mul eΓ _ _)
theorem stabK_transport (eG : G ≃* G') (eΓ : Γ ≃* Γ') (hι : ∀ γ, ι' (eΓ γ) = eG (ι γ))
    (hJ : ∀ x, x ∈ J' ↔ eG.symm x ∈ J) (y : G) (γ : stab ι J y) :
    ((stabK ι' (stabTransport eG eΓ hι hJ y γ) : J') : G') = eG (stabK ι γ : G) := by
  show ((eG y)⁻¹ * ι' (eΓ (γ : Γ)) * eG y)⁻¹ = eG ((y⁻¹ * ι (γ : Γ) * y)⁻¹)
  rw [hι]
  simp only [map_mul, map_inv]
def transport (P : ClassPres ι S σ ρ J χ) (eG : G ≃* G') (eΓ : Γ ≃* Γ') (hι : ∀ γ, ι' (eΓ γ) = eG (ι γ))
    (hρ : ∀ γ, ρ' (eΓ γ) = ρ γ) (hJ : J' = J.map eG.toMonoidHom)
    (hχ : ∀ (k : J) (hk : eG k ∈ J'), χ' ⟨eG k, hk⟩ = χ k) : ClassPres ι' S σ ρ' J' χ' :=
  have hJ' : ∀ x, x ∈ J' ↔ eG.symm x ∈ J := fun x => by subst hJ; exact Subgroup.mem_map_equiv
  { y := fun c => eG (P.y c)
    reps := by
      intro h'
      obtain ⟨c, ⟨γ, k, hk⟩, hu⟩ := P.reps (eG.symm h')
      refine ⟨c, ⟨eΓ γ, ⟨eG k, (hJ' _).2 (by rw [MulEquiv.symm_apply_apply]; exact k.2)⟩, ?_⟩, ?_⟩
      · show h' = ι' (eΓ γ) * eG (P.y c) * eG (k : G)
        rw [hι, ← map_mul, ← map_mul, ← hk, MulEquiv.apply_symm_apply]
      · rintro c' ⟨γ', k', hk'⟩
        refine hu c' ⟨eΓ.symm γ', ⟨eG.symm k', (hJ' _).1 k'.2⟩, ?_⟩
        rw [hk']
        have e : ι (eΓ.symm γ') = eG.symm (ι' γ') := by
          rw [MulEquiv.eq_symm_apply, ← hι, MulEquiv.apply_symm_apply]
        rw [e]
        simp only [map_mul, MulEquiv.symm_apply_apply]
    stabI := fun c => (P.stabI c).trans (stabTransport eG eΓ hι hJ' (P.y c))
    coef := P.coef
    coef_li := P.coef_li
    coef_span := P.coef_span
    coef_pair := P.coef_pair
    coef_act := by
      intro c g x
      have hk : stabK ι' (stabTransport eG eΓ hι hJ' (P.y c) (P.stabI c g)) =
          ⟨eG (stabK ι (P.stabI c g) : G), (hJ' _).2 (by rw [MulEquiv.symm_apply_apply]; exact (stabK ι (P.stabI c g)).2)⟩ :=
        Subtype.ext (stabK_transport eG eΓ hι hJ' (P.y c) (P.stabI c g))
      show P.coef (S.ρ c g x) = (χ' (stabK ι' (stabTransport eG eΓ hι hJ' (P.y c) (P.stabI c g))) : ℂ) •
        ρ' (eΓ (P.stabI c g : Γ)) (P.coef x)
      rw [hk, hχ, hρ, P.coef_act] }
end ClassPres
end Formalism.IndefR.Bridge


