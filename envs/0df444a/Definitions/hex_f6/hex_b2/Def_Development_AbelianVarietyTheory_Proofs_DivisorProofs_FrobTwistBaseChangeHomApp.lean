-- Prove2me | Definitions.hex_f6.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FrobTwistBaseChangeHomApp
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_FrobTwistBaseChangeHomApp
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-03T09:48:57.401156+00:00
-- url     : https://prove2.me/theorems/f6b276a7-a1cc-58d5-9e99-b4794cc7f64c
-- title:
--   Frob Twist Base Change Hom App
-- statement:
--   Definitions and structural lemmas for Frob Twist Base Change Hom App, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FrobTwistBaseChangeHomApp.lean

import Mathlib
import Definitions.hex_fa.hex_39.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToBaseChangePtsBijective
import Definitions.hex_28.hex_f6.Def_Development_AbelianVarietyTheory_Definitions_Divisors_PrismaticDieudonnePerfdIff
import Definitions.hex_ad.hex_31.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsFrobGBaseChange
import Theorems.hex_2d.hex_14.Thm_GlobalTheory_AugCot_baseChangeAug_tmul
import Theorems.hex_c3.hex_22.Thm_GlobalTheory_AugCot_baseChangeEquiv_tmul_d
import Theorems.hex_7d.hex_50.Thm_GlobalTheory_AugCot_mvPolynomialBasis_apply
import Theorems.hex_ba.hex_1d.Thm_GlobalTheory_IsBicharacter_baseChange
import Theorems.hex_46.hex_48.Thm_GlobalTheory_IsBicharacter_map
import Theorems.hex_f4.hex_9c.Thm_GlobalTheory_IsPerfectBicharacter_baseChange
import Theorems.hex_94.hex_66.Thm_GlobalTheory_PDivGroup_muLieGen_dlogT
import Theorems.hex_5e.hex_ce.Thm_GlobalTheory_PDivGroup_rigExtMap_id
import Theorems.hex_0a.hex_70.Thm_GlobalTheory_PDivGroup_rigExtMap_mk
import Theorems.hex_db.hex_61.Thm_GlobalTheory_PDivGroup_tateLevel_apply
import Theorems.hex_24.hex_51.Thm_GlobalTheory_PDiv_digit_zero
import Theorems.hex_af.hex_03.Thm_GlobalTheory_PDiv_muChar_muT
import Theorems.hex_2e.hex_b5.Thm_GlobalTheory_PerfdLat_ConstTate_Stable_add
import Theorems.hex_4a.hex_3d.Thm_ReciprocityTheory_PGsh_IsPtDer_map_one
import Theorems.hex_17.hex_5b.Thm_Reformulated_AutPerF_AinfInv_liftFracWitt_algebraMap
import Theorems.hex_6e.hex_fa.Thm_Reformulated_AutPerF_Ainf_ofWitt_teichmuller
import Theorems.hex_cd.hex_fd.Thm_Reformulated_AutPerF_Ainf_theta_xi
import Theorems.hex_30.hex_e8.Thm_Reformulated_AutPerF_BcrisPlus_liftFracWitt_algebraMap
import Theorems.hex_aa.hex_eb.Thm_Reformulated_AutPerF_BcrisPlus_theta_algebraMap
import Theorems.hex_a8.hex_6a.Thm_Reformulated_AutPerF_Bcris_logTeich_one
import Theorems.hex_cc.hex_11.Thm_Reformulated_AutPerF_Bcris_toBdR_algebraMap_padic
import Theorems.hex_b8.hex_3c.Thm_Reformulated_AutPerF_BdRPlus_mapEquiv_apply
import Theorems.hex_ec.hex_21.Thm_Reformulated_AutPerF_BdRPlus_thetaC_wittSection
import Theorems.hex_c9.hex_36.Thm_Reformulated_AutPerF_BdR_map_algebraMap
import Theorems.hex_24.hex_3f.Thm_Reformulated_AutPerF_BdR_map_algebraMap_padic
import Theorems.hex_66.hex_ea.Thm_Reformulated_AutPerF_BdR_map_refl
import Theorems.hex_54.hex_a7.Thm_Reformulated_AutPerF_Bst_frob_algebraMap
import Theorems.hex_4b.hex_33.Thm_Reformulated_AutPerF_Bst_frob_algebraMap_padic
import Theorems.hex_a9.hex_03.Thm_Reformulated_AutPerF_Bst_frob_logFlat
import Theorems.hex_ab.hex_6d.Thm_Reformulated_AutPerF_Bst_induction_on
import Theorems.hex_b9.hex_38.Thm_Reformulated_AutPerF_Bst_map_algebraMap
import Theorems.hex_b2.hex_9e.Thm_Reformulated_AutPerF_Bst_map_algebraMap_padic
import Theorems.hex_7c.hex_95.Thm_Reformulated_AutPerF_Bst_map_id
import Theorems.hex_00.hex_38.Thm_Reformulated_AutPerF_Bst_map_logFlat
import Theorems.hex_51.hex_36.Thm_Reformulated_AutPerF_Bst_monodromy_algebraMap
import Theorems.hex_32.hex_c0.Thm_Reformulated_AutPerF_Bst_monodromy_logFlat
import Theorems.hex_81.hex_a5.Thm_Reformulated_AutPerF_Bst_monodromy_u
import Theorems.hex_a7.hex_f0.Thm_Reformulated_AutPerF_Bst_polynomialEquiv_C
import Theorems.hex_93.hex_32.Thm_Reformulated_AutPerF_Bst_polynomialEquiv_X
import Theorems.hex_1c.hex_d6.Thm_Reformulated_AutPerF_Bst_toBdR_algebraMap
import Theorems.hex_9e.hex_63.Thm_Reformulated_AutPerF_Bst_toBdR_algebraMap_padic
import Theorems.hex_1b.hex_8b.Thm_Reformulated_AutPerF_Bst_toBdR_logFlat
import Theorems.hex_2e.hex_0c.Thm_Reformulated_AutPerF_OCK_coe_ofInteger
import Theorems.hex_b4.hex_18.Thm_Reformulated_AutPerF_PFlat_div_self
import Theorems.hex_e4.hex_d8.Thm_Reformulated_AutPerF_PFlat_twist_div
import Theorems.hex_e5.hex_ba.Thm_Reformulated_AutPerF_PFlat_twist_div_self
import Theorems.hex_c4.hex_d8.Thm_Reformulated_AutPerF_awayMap_algebraMap
import Theorems.hex_31.hex_43.Thm_Reformulated_AutPerF_fracWittLift_algebraMap
import Theorems.hex_0e.hex_48.Thm_Reformulated_AutPerF_thetaC_algClToBdRPlus
import Theorems.hex_b5.hex_a0.Thm_Reformulated_AutPerF_thetaC_padicAlgClToBdRPlus
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.AugCot.baseChangeAug_tmul
attribute [local simp] GlobalTheory.AugCot.baseChangeEquiv_tmul_d
attribute [local simp] GlobalTheory.AugCot.mvPolynomialBasis_apply
attribute [local simp] GlobalTheory.PDiv.digit_zero
attribute [local simp] GlobalTheory.PDiv.muChar_muT
attribute [local simp] GlobalTheory.PDivGroup.muLieGen_dlogT
attribute [local simp] GlobalTheory.PDivGroup.rigExtMap_id
attribute [local simp] GlobalTheory.PDivGroup.rigExtMap_mk
attribute [local simp] GlobalTheory.PDivGroup.tateLevel_apply
attribute [local simp] Reformulated.AutPerF.Ainf.ofWitt_teichmuller
attribute [local simp] Reformulated.AutPerF.Ainf.theta_xi
attribute [local simp] Reformulated.AutPerF.AinfInv.liftFracWitt_algebraMap
attribute [local simp] Reformulated.AutPerF.Bcris.logTeich_one
attribute [local simp] Reformulated.AutPerF.Bcris.toBdR_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.BcrisPlus.liftFracWitt_algebraMap
attribute [local simp] Reformulated.AutPerF.BcrisPlus.theta_algebraMap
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
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_u
attribute [local simp] Reformulated.AutPerF.Bst.polynomialEquiv_C
attribute [local simp] Reformulated.AutPerF.Bst.polynomialEquiv_X
attribute [local simp] Reformulated.AutPerF.Bst.toBdR_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.toBdR_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.toBdR_logFlat
attribute [local simp] Reformulated.AutPerF.OCK.coe_ofInteger
attribute [local simp] Reformulated.AutPerF.PFlat.div_self
attribute [local simp] Reformulated.AutPerF.PFlat.twist_div
attribute [local simp] Reformulated.AutPerF.PFlat.twist_div_self
attribute [local simp] Reformulated.AutPerF.awayMap_algebraMap
attribute [local simp] Reformulated.AutPerF.fracWittLift_algebraMap
attribute [local simp] Reformulated.AutPerF.thetaC_algClToBdRPlus
attribute [local simp] Reformulated.AutPerF.thetaC_padicAlgClToBdRPlus


set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open TensorProduct Coalgebra Bialgebra WithConv CategoryTheory
namespace GlobalTheory
namespace PDiv
section Over
variable {R R' R'' : Type} [CommRing R] [CommRing R'] [CommRing R''] [Algebra R R']
  {A A'' : Type} [CommRing A] [Bialgebra R A] [CommRing A''] [Bialgebra R'' A'']
def SemiBialgHom.liftOver {ρ : R →+* R''} (f : SemiBialgHom ρ A A'') (τ : R' →+* R'')
    (h : ∀ r, ρ r = τ (algebraMap R R' r)) : SemiBialgHom τ (R' ⊗[R] A) A'' :=
  letI : Algebra R A'' := ((algebraMap R'' A'').comp ρ).toAlgebra
  let g : R' ⊗[R] A →ₐ[R] A'' := Algebra.TensorProduct.lift
    { (algebraMap R'' A'').comp τ with commutes' := fun r => congrArg (algebraMap R'' A'') (h r).symm }
    { f.toRingHom with commutes' := f.map_algebraMap } fun _ _ => .all _ _
  have hg : ∀ r a, g (r ⊗ₜ a) = τ r • f a := fun r a => (Algebra.smul_def (τ r) (f a)).symm
  have hs : ∀ (r : R') x, g (r • x) = τ r • g x := fun r x => by
    induction x with
    | zero => simp
    | add x y hx hy => simp only [smul_add, map_add, hx, hy]
    | tmul s a => rw [smul_tmul', hg, hg, smul_eq_mul, map_mul, mul_smul]
  { toRingHom := g
    smul_map := hs
    counit_map := fun x => by
      change counit (g x) = _
      induction x with
      | zero => simp
      | add x y hx hy => simp only [map_add, hx, hy]
      | tmul r a =>
        rw [hg, map_smul, f.counit_map, TensorProduct.counit_tmul, h]
        simp [Algebra.smul_def, mul_comm]
    comul_map := fun x => by
      change comul (g x) = _
      induction x with
      | zero => simp
      | add x y hx hy => simp only [map_add, hx, hy]
      | tmul r a =>
        rw [← mul_one r, ← smul_eq_mul, ← smul_tmul', hs, map_smul, map_smul, map_smulₛₗ, hg, map_one,
          one_smul]
        congr 1
        change _ = TensorProduct.map _ _ (comul (toBaseChange R R' A a))
        rw [← SemiBialgHom.two_comul, ← SemiBialgHom.two_comul]
        generalize comul (R := R) a = c
        induction c with
        | zero => simp
        | add x y hx hy => simp only [map_add, hx, hy]
        | tmul a b => simp [hg] }
@[simp] theorem SemiBialgHom.liftOver_tmul {ρ : R →+* R''} (f : SemiBialgHom ρ A A'')
    (τ : R' →+* R'') (h : ∀ r, ρ r = τ (algebraMap R R' r)) (r : R') (a : A) :
    f.liftOver τ h (r ⊗ₜ a) = τ r • f a := (Algebra.smul_def (τ r) (f a)).symm
end Over
section Frobenius
variable {p : ℕ} [hp : Fact p.Prime] {R : Type} [CommRing R]
abbrev frobRing (h : (p : R) = 0) : R →+* R := SS.FrobField.powHom R p 1 hp.out h
@[simp] theorem frobRing_apply (h : (p : R) = 0) (r : R) : frobRing h r = r ^ p :=
  congrArg (r ^ ·) (pow_one p)
omit hp in

theorem natCast_eq_zero_of_algebra (h : (p : R) = 0) (A : Type) [CommRing A] [Algebra R A] :
    (p : A) = 0 := by
  rw [← map_natCast (algebraMap R A), h, map_zero]
def frobBialg (h : (p : R) = 0) (A : Type) [CommRing A] [Bialgebra R A] :
    SemiBialgHom (frobRing h) A A where
  toRingHom := frobRing (natCast_eq_zero_of_algebra h A)
  smul_map r a := by simp only [frobRing_apply, smul_pow]
  counit_map a := by simp only [frobRing_apply, counit_pow]
  comul_map a := by
    rw [frobRing_apply, comul_pow, ← frobRing_apply (natCast_eq_zero_of_algebra h (A ⊗[R] A))]
    generalize comul (R := R) a = c
    induction c with
    | zero => simp only [map_zero]
    | add x y hx hy => simp only [map_add, hx, hy]
    | tmul a b => simp [Algebra.TensorProduct.tmul_pow]
@[simp] theorem frobBialg_apply (h : (p : R) = 0) {A : Type} [CommRing A] [Bialgebra R A] (a : A) :
    frobBialg h A a = a ^ p := frobRing_apply (natCast_eq_zero_of_algebra h A) a
end Frobenius
end PDiv
namespace PDivGroup
open PDiv
section Over
variable {p : ℕ} {O O' O'' : Type} [CommRing O] [CommRing O'] [CommRing O''] [Algebra O O']
  {G : PDivGroup p O}
def SemiHom.liftOver {G'' : PDivGroup p O''} {ρ : O →+* O''} (s : SemiHom ρ G'' G) (τ : O' →+* O'')
    (h : ∀ r, ρ r = τ (algebraMap O O' r)) : SemiHom τ G'' (G.baseChange O') :=
  ⟨fun n => (s.app n).liftOver τ h, fun n x => by
    induction x using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => simp only [map_add, hx, hy]
    | tmul r a => simp [s.res_app]⟩
@[simp] theorem SemiHom.liftOver_app {G'' : PDivGroup p O''} {ρ : O →+* O''} (s : SemiHom ρ G'' G)
    (τ : O' →+* O'') (h : ∀ r, ρ r = τ (algebraMap O O' r)) (n : ℕ) (r : O') (a : G.A n) :
    (s.liftOver τ h).app n (r ⊗ₜ a) = τ r • s.app n a := (s.app n).liftOver_tmul τ h r a
variable (O') in

theorem baseChange_induction (n : ℕ) {P : (G.baseChange O').A n → Prop} (h0 : P 0)
    (h1 : ∀ (r : O') a, P (r • (G.toBase O').app n a)) (h2 : ∀ x y, P x → P y → P (x + y))
    (x : (G.baseChange O').A n) : P x := by
  induction x using TensorProduct.induction_on with
  | zero => exact h0
  | add x y hx hy => exact h2 x y hx hy
  | tmul r a =>
    have e : r • (G.toBase O').app n a = r ⊗ₜ[O] a := by rw [toBase_app, smul_tmul', smul_eq_mul, mul_one]
    exact e ▸ h1 r a
variable [Fact p.Prime]
end Over
variable {p : ℕ} [Fact p.Prime] {R S : Type} [CommRing R] [CommRing S] (h : (p : R) = 0)
  (G : PDivGroup p R) {H K : PDivGroup p R}
def absFrob : SemiHom (frobRing h) G G :=
  ⟨fun n => frobBialg h (G.A n), fun n a => by simp only [frobBialg_apply, map_pow]⟩
@[simp] theorem absFrob_app (n : ℕ) (a : G.A n) : (absFrob h G).app n a = a ^ p :=
  frobBialg_apply h a
def frobTwist : PDivGroup p R :=
  letI := (frobRing h).toAlgebra
  G.baseChange R
@[simp] theorem frobTwist_height : (frobTwist h G).height = G.height := rfl
def frobProj : SemiHom (frobRing h) (frobTwist h G) G :=
  letI := (frobRing h).toAlgebra
  G.toBase R
variable {G} in

def frobLift (s : SemiHom (frobRing h) H G) : H ⟶ frobTwist h G :=
  letI := (frobRing h).toAlgebra
  SemiHom.lift (O := R) (O' := R) s
variable {G} in

@[simp] theorem frobLift_app_frobProj (s : SemiHom (frobRing h) H G) (n : ℕ) (a : G.A n) :
    (frobLift h s).app n ((frobProj h G).app n a) = s.app n a :=
  letI := (frobRing h).toAlgebra
  (SemiHom.lift_app (O := R) (O' := R) s n 1 a).trans (one_smul _ _)
def relFrob : G ⟶ frobTwist h G := frobLift h (absFrob h G)
def frobTwistDual : (frobTwist h G).dual ≅ frobTwist h G.dual :=
  letI := (frobRing h).toAlgebra
  PerfdLat.dualBaseChange R G
def verschiebung : frobTwist h G ⟶ G :=
  (frobTwist h G).bidual.hom ≫
    dualHom _ _ (relFrob h G.dual ≫ (frobTwistDual h G).inv) ≫ G.bidual.inv
variable {G}
def frobTwistMap (f : G ⟶ H) : frobTwist h G ⟶ frobTwist h H :=
  letI := (frobRing h).toAlgebra
  baseChangeMap R f
@[simp] theorem frobTwistMap_app_frobProj (f : G ⟶ H) (n : ℕ) (a : H.A n) :
    (frobTwistMap h f).app n ((frobProj h H).app n a) = (frobProj h G).app n (f.app n a) := rfl
theorem frobTwist_induction (n : ℕ) {P : (frobTwist h G).A n → Prop} (h0 : P 0)
    (h1 : ∀ (r : R) a, P (r • (frobProj h G).app n a)) (h2 : ∀ x y, P x → P y → P (x + y))
    (x : (frobTwist h G).A n) : P x :=
  letI := (frobRing h).toAlgebra
  baseChange_induction R n h0 h1 h2 x
theorem frobTwist_hom_ext {f g : H ⟶ frobTwist h G}
    (e : ∀ n a, f.app n ((frobProj h G).app n a) = g.app n ((frobProj h G).app n a)) : f = g :=
  letI := (frobRing h).toAlgebra
  baseChange_hom_ext e
@[simp] theorem frobTwistMap_id : frobTwistMap h (𝟙 G) = 𝟙 _ := frobTwist_hom_ext h fun _ _ => rfl
@[simp] theorem relFrob_app_frobProj (n : ℕ) (a : G.A n) :
    (relFrob h G).app n ((frobProj h G).app n a) = a ^ p :=
  (frobLift_app_frobProj h _ n a).trans (absFrob_app h G n a)
def SemiHom.frobTwist (h' : (p : S) = 0) {σ : R →+* S} {G' : PDivGroup p S} (s : SemiHom σ G' G) :
    SemiHom σ (frobTwist h' G') (frobTwist h G) :=
  letI := (frobRing h).toAlgebra
  ((frobProj h' G').comp s).liftOver σ fun r =>
    (frobRing_apply h' _).trans ((map_pow σ r p).symm.trans (congrArg σ (frobRing_apply h r).symm))
@[simp] theorem SemiHom.frobTwist_app_frobProj (h' : (p : S) = 0) {σ : R →+* S}
    {G' : PDivGroup p S} (s : SemiHom σ G' G) (n : ℕ) (a : G.A n) :
    (s.frobTwist h h').app n ((frobProj h G).app n a) = (frobProj h' G').app n (s.app n a) :=
  letI := (frobRing h).toAlgebra
  (SemiHom.liftOver_app ((frobProj h' G').comp s) σ _ n 1 a).trans
    (by rw [map_one, one_smul, SemiHom.comp_app])
section BaseChange
variable (h' : (p : S) = 0) [Algebra R S] (G)
def frobProjBaseChange :
    SemiHom (frobRing h') ((frobTwist h G).baseChange S) (G.baseChange S) :=
  (((frobTwist h G).toBase S).comp (frobProj h G)).liftOver (frobRing h') fun r => by
    simp only [RingHom.comp_apply, frobRing_apply, map_pow]
def frobTwistBaseChange : frobTwist h' (G.baseChange S) ≅ (frobTwist h G).baseChange S where
  hom := ((G.toBase S).frobTwist h h').lift
  inv := frobLift h' (frobProjBaseChange h G h')
  hom_inv_id := frobTwist_hom_ext h' fun n x => by
    refine (congrArg (((G.toBase S).frobTwist h h').lift.app n)
      (frobLift_app_frobProj h' (frobProjBaseChange h G h') n x)).trans ?_
    change _ = (frobProj h' (G.baseChange S)).app n x
    induction x using baseChange_induction S (G := G) n with
    | h0 => simp only [map_zero]
    | h2 x y hx hy => simp only [map_add, hx, hy]
    | h1 r a =>
      rw [SemiBialgHom.smul_map, SemiBialgHom.smul_map, map_smul]
      congr 1
      refine (congrArg _ (SemiHom.liftOver_app _ _ _ n 1 a)).trans ?_
      rw [map_one, one_smul]
      exact (SemiHom.lift_app _ n 1 _).trans ((one_smul _ _).trans
        (SemiHom.frobTwist_app_frobProj h h' _ n a))
  inv_hom_id := baseChange_hom_ext fun n x => by
    refine (congrArg ((frobLift h' (frobProjBaseChange h G h')).app n)
      ((SemiHom.lift_app ((G.toBase S).frobTwist h h') n 1 x).trans (one_smul _ _))).trans ?_
    change _ = ((frobTwist h G).toBase S).app n x
    induction x using frobTwist_induction h (G := G) n with
    | h0 => simp only [map_zero]
    | h2 x y hx hy => simp only [map_add, hx, hy]
    | h1 r a =>
      rw [SemiBialgHom.smul_map, SemiBialgHom.smul_map, SemiHom.frobTwist_app_frobProj, map_smul,
        frobLift_app_frobProj]
      exact congrArg _ ((SemiHom.liftOver_app _ _ _ n 1 a).trans (by rw [map_one, one_smul]; rfl))
end BaseChange
end PDivGroup
end GlobalTheory


