-- Prove2me | Definitions.hex_e2.hex_10.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsStratHom
-- name    : Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsStratHom
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-04T06:34:41.504869+00:00
-- url     : https://prove2.me/theorems/e2106ba4-adf5-559b-8f3e-d4d2d7fe7c8a
-- title:
--   Is Strat Hom
-- statement:
--   Definitions and structural lemmas for Is Strat Hom, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/NonGaloisDescent/IsStratHom.lean

import Mathlib
import Definitions.hex_e6.hex_dd.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsAdicCompleteOfPowLe
import Definitions.hex_30.hex_f0.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_MemBallOfGaugeLt
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_25.hex_df.Thm_GlobalTheory_PrincipalCompletion_complete
import Theorems.hex_d4.hex_7a.Thm_P2M_GlobalTheory_Prism_Delta_map___of_map___51a3f1233256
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
noncomputable section
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc TensorProduct PowerSeries GlobalTheory.Prism GlobalTheory.BKReal
open scoped Formalism.Per NNReal
namespace GlobalTheory.BSP
variable {l : ℕ} [hl : Fact l.Prime]
structure BK (K : FinExt l) where

  a : ℕ
  [a_ne : NeZero a]

  Ep : Polynomial (Wq l a)
  monic : Ep.Monic
  deg_pos : 0 < Ep.natDegree
  dvd_coeff : ∀ i < Ep.natDegree, (l : Wq l a) ∣ Ep.coeff i
  coeff_zero : ∃ w : (Wq l a)ˣ, Ep.coeff 0 = (l : Wq l a) * w
  not_expand : ∃ i, ¬ l ∣ i ∧ Ep.coeff i ≠ 0

  str : ↥(OL K) ≃+* ((Wq l a)⟦X⟧ ⧸ Ideal.span {(Ep : (Wq l a)⟦X⟧)})
  isUnit_δ : IsUnit ((deltaS l a).δ (Ep : (Wq l a)⟦X⟧))
  complete : IsAdicComplete (Ideal.span {(l : (Wq l a)⟦X⟧)} ⊔ Ideal.span {(Ep : (Wq l a)⟦X⟧)}) (Wq l a)⟦X⟧

  flat : OCb l

  ev : (Wq l a)⟦X⟧ →+* Ainf l
  ev_X : ev X = WittVector.teichmuller l flat
  ev_C : ∀ w, ev (C w) = wA l a w
  ev_frob : ∀ x, ev (frobS l a x) = WittVector.frobenius (ev x)
  span_ev : Ideal.span {ev (Ep : (Wq l a)⟦X⟧)} = RingHom.ker (Per.θ l)
  θ_ev : ∀ (r : ↥(OL K)) (x : (Wq l a)⟦X⟧), Ideal.Quotient.mk _ x = str r → Per.θ l (ev x) = intToOC K r
  gal_w : ∀ (g : ↥(GK K)) (w : Wq l a), Per.σA (g : GQ l) (wA l a w) = wA l a w
attribute [instance] BK.a_ne
namespace BK
variable {K : FinExt l} (bk : BK K)
abbrev S : Type := (Wq l bk.a)⟦X⟧
abbrev E : bk.S := (bk.Ep : (Wq l bk.a)⟦X⟧)
theorem E_ne_zero : bk.E ≠ 0 := fun h => bk.monic.ne_zero (Polynomial.coe_eq_zero_iff.1 h)
def prism : Obj l ↥(OL K) where
  A := bk.S
  D := deltaS l bk.a
  I := Ideal.span {bk.E}
  inv := invertible_span_singleton (mem_nonZeroDivisors_of_ne_zero bk.E_ne_zero)
  complete := bk.complete
  l_mem := Delta.l_mem_of_isUnit hl.out.pos _ bk.isUnit_δ
  bdd := ⟨0, fun x ⟨m, hm⟩ => by
    have h := congrArg bk.str.symm hm
    rw [map_mul, map_pow, map_natCast, map_zero] at h
    have h2 := (mul_eq_zero.1 h).resolve_left (pow_ne_zero _ (Nat.cast_ne_zero.2 hl.out.ne_zero))
    rw [pow_zero, one_mul]
    exact bk.str.symm.injective (h2.trans (map_zero _).symm)⟩
  str := bk.str.toRingHom
def toP : bk.S ≃+* bk.prism.A := RingEquiv.refl _
variable {bk} in

def hf {B : Obj l ↥(OL K)} (f : Hom bk.prism B) : bk.S →+* B.A := f.f
def ι : Hom bk.prism (ainfObj K) where
  f := bk.ev
  f_δ := (deltaS l bk.a).map_δ_of_map_φ (ainfDelta l) ainf_torsionFree bk.ev bk.ev_frob
  f_I x hx := by
    obtain ⟨y, rfl⟩ := (Ideal.mem_span_singleton' (α := bk.S)).1 hx
    change bk.ev (y * bk.E) ∈ RingHom.ker (Per.θ l)
    rw [← bk.span_ev, map_mul]
    exact Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton_self _)
  f_str r x h := ((isAinf_ainfObj K).mk_eq_str_iff r (bk.ev x)).2 (bk.θ_ev r x h)
abbrev J : Ideal bk.S := Ideal.span {(l : bk.S)} ⊔ Ideal.span {bk.E}
def ρ₀ : ℝ≥0 := (l : ℝ≥0) ^ (-(1 / (bk.Ep.natDegree : ℝ)))
def evW : bk.S →+* WCb l := (inclW l).comp bk.ev
def FixFlat (g : ↥(GK K)) : Prop := Per.σF (g : GQ l) bk.flat = bk.flat
def IsPer (τ : Ainf l) : Prop :=
  WittVector.frobenius τ = bk.ev bk.E * τ ∧ ∃ (ε : OCb l) (η : (Ainf l)ˣ), GlobalTheory.MemLoc.IsEps ε ∧
    WittVector.frobenius τ = η * (WittVector.teichmuller l ε - 1)
def OE : Subring (WCb l) where
  carrier := {w | ∀ n : ℕ, ∃ (m : ℕ) (s : bk.S) (y : WCb l), bk.evW X ^ m * w = bk.evW s + (l : WCb l) ^ n * y}
  zero_mem' _ := ⟨0, 0, 0, by simp⟩
  one_mem' _ := ⟨0, 1, 0, by simp⟩
  neg_mem' hw n := by
    obtain ⟨m, s, y, h⟩ := hw n
    exact ⟨m, -s, -y, by rw [map_neg]; linear_combination -h⟩
  add_mem' hw hw' n := by
    obtain ⟨m, s, y, h⟩ := hw n
    obtain ⟨m', s', y', h'⟩ := hw' n
    refine ⟨m + m', X ^ m' * s + X ^ m * s', bk.evW X ^ m' * y + bk.evW X ^ m * y', ?_⟩
    rw [map_add, map_mul, map_mul, map_pow, map_pow]
    linear_combination bk.evW X ^ m' * h + bk.evW X ^ m * h'
  mul_mem' {w w'} hw hw' n := by
    obtain ⟨m, s, y, h⟩ := hw n
    obtain ⟨m', s', y', h'⟩ := hw' n
    refine ⟨m + m', s * s', bk.evW s * y' + y * (bk.evW X ^ m' * w'), ?_⟩
    rw [map_mul]
    linear_combination (bk.evW X ^ m' * w') * h + bk.evW s * h'
abbrev DS (ρ : ℝ≥0) : Type := Disc l (X : bk.S) ρ
abbrev DA (ρ : ℝ≥0) : Type := Disc l (bk.ev X) ρ
abbrev iA : Ainf l →+* bk.DA bk.ρ₀ := toDisc l (bk.ev X) bk.ρ₀
abbrev iS : bk.S →+* bk.DA bk.ρ₀ := bk.iA.comp bk.ev
end BK
abbrev Digits (l : ℕ) : Type := {α : ℕ →₀ ℕ // ∀ i, α i < l}
structure Env {K : FinExt l} (bk : BK K) (B : Obj l ↥(OL K)) (d p : B.A) where

  Q : Obj l ↥(OL K)

  inl : Hom B Q

  inr : Hom bk.prism Q
  univ : ∀ (C : Obj l ↥(OL K)) (f : Hom B C) (g : Hom bk.prism C), ∃! h : Hom Q C, h.comp inl = f ∧ h.comp inr = g

  w : Q.A
  w_eq : BK.hf inr X = inl.f p + inl.f d * w
  I_eq : Q.I = Ideal.span {inl.f d}

  tb : TopBasis inl.f (Ideal.span {(l : B.A)} ⊔ B.I) (Digits l)
  tb_b : ∀ α, tb.b α = α.1.prod fun i n => (Q.D.δ^[i] w) ^ n
def IsFrame {K : FinExt l} (bk : BK K) (B : Obj l ↥(OL K)) (d p : B.A) : Prop :=
  B.I = Ideal.span {d} ∧ Ideal.Quotient.mk B.I p = B.str (bk.str.symm (Ideal.Quotient.mk _ X))
structure Strat {K : FinExt l} (bk : BK K) (d : ℕ) where

  a : ℕ

  b : ℕ

  A : Matrix (Fin d) (Fin d) bk.S

  A' : Matrix (Fin d) (Fin d) bk.S
  A_mul : A * A' = bk.E ^ b • (1 : Matrix (Fin d) (Fin d) bk.S)

  ε : ∀ {B : Obj l ↥(OL K)}, Hom bk.prism B → Hom bk.prism B → Matrix (Fin d) (Fin d) B.A
  ε_refl : ∀ {B} (f : Hom bk.prism B), ε f f = 1
  ε_trans : ∀ {B} (f g h : Hom bk.prism B), ε f g * ε g h = ε f h
  ε_nat : ∀ {B B'} (k : Hom B B') (f g : Hom bk.prism B), (ε f g).map k.f = ε (k.comp f) (k.comp g)
  ε_φ : ∀ {B} (f g : Hom bk.prism B), BK.hf g bk.E ^ a • (A.map (BK.hf f) * (ε f g).map B.D.φ) =
    BK.hf f bk.E ^ a • (ε f g * A.map (BK.hf g))
structure Framed {K : FinExt l} {bk : BK K} {d : ℕ} (S : Strat bk d) (M : FCrys l ↥(OL K))
    (e : Module.Basis (Fin d) bk.prism.A (M.M bk.prism)) : Prop where
  tr : ∀ {B} (f g : Hom bk.prism B) (j : Fin d), M.tr g (e j) = ∑ i, S.ε f g i j • M.tr f (e i)
  Φ : ∀ j : Fin d, IsFrac (bk.toP bk.E)
    (M.Φ bk.prism ⟨bk.toP bk.E, Ideal.mem_span_singleton_self _⟩ (e j)) (∑ i, bk.toP (S.A i j) • e i) S.a
structure IsStratHom {K : FinExt l} {bk : BK K} {d d' : ℕ} (S : Strat bk d) (S' : Strat bk d')
    (Y : Matrix (Fin d') (Fin d) bk.S) : Prop where
  φ : bk.E ^ S.a • (S'.A * Y.map (frobS l bk.a)) = bk.E ^ S'.a • (Y * S.A)
  ε : ∀ {B} (f g : Hom bk.prism B), S'.ε f g * Y.map (BK.hf g) = Y.map (BK.hf f) * S.ε f g
abbrev zW {m n : Type} (M : Matrix m n ℤ_[l]) : Matrix m n (WCb l) := M.map (algebraMap ℤ_[l] (WCb l))
structure MReal {K : FinExt l} {bk : BK K} {d : ℕ} (S : Strat bk d) (ρ : ↥(GK K) → Matrix (Fin d) (Fin d) ℤ_[l])
    (T : Matrix (Fin d) (Fin d) (WCb l)) : Prop where
  unit : IsUnit T
  φ : bk.evW bk.E ^ S.a • T.map (frobW l) = T * S.A.map bk.evW
  gal : ∀ g : ↥(GK K), zW (ρ g) * T.map (galW l (g : GQ l)) =
    T * (S.ε bk.ι ((ainfHom K g).comp bk.ι)).map (inclW l)
structure Seed {K : FinExt l} (bk : BK K) (d : ℕ) (ρ : ↥(GK K) → Matrix (Fin d) (Fin d) ℤ_[l]) (τ : Ainf l) where

  N : ℕ

  c₁ : ℕ

  c₂ : ℕ

  c₃ : ℕ

  F : Matrix (Fin d) (Fin d) (Wq l bk.a)

  F' : Matrix (Fin d) (Fin d) (Wq l bk.a)
  F_mul : F * F' = (l : Wq l bk.a) ^ c₃ • (1 : Matrix (Fin d) (Fin d) (Wq l bk.a))

  X : Matrix (Fin d) (Fin d) bk.S

  X' : Matrix (Fin d) (Fin d) bk.S
  X_mul : X * X' = ((l : bk.S) ^ c₂ * bk.E ^ (2 * N)) • (1 : Matrix (Fin d) (Fin d) bk.S)
  nopole : ∀ {B : Obj l ↥(OL K)} (f g : Hom bk.prism B), ∃ k : ℕ, ∀ i j,
    BK.hf f bk.E ^ (2 * N) ∣ (l : B.A) ^ k * (X'.map (BK.hf f) * X.map (BK.hf g)) i j

  W : Matrix (Fin d) (Fin d) (bk.DA bk.ρ₀)

  W' : Matrix (Fin d) (Fin d) (bk.DA bk.ρ₀)
  W_mul : W * W' = bk.iA τ ^ (2 * N) • (1 : Matrix (Fin d) (Fin d) (bk.DA bk.ρ₀))
  φ : ∀ Φ : bk.DA bk.ρ₀ →+* bk.DA bk.ρ₀, IsDiscMap WittVector.frobenius Φ →
    ((l : bk.DA bk.ρ₀) ^ c₁) • (W * X'.map bk.iS).map Φ =
      bk.iS (frobS l bk.a bk.E) ^ N • (W * X'.map bk.iS * F.map (bk.iS.comp C))
  gal : ∀ (g : ↥(GK K)) (G : bk.DA bk.ρ₀ →+* bk.DA bk.ρ₀), IsDiscMap (Per.σA (g : GQ l)) G →
    bk.iA (bk.ev bk.E * τ) ^ N • ((ρ g).map (bk.iA.comp (algebraMap ℤ_[l] (Ainf l))) * (W * X'.map bk.iS).map G) =
      bk.iA (Per.σA (g : GQ l) (bk.ev bk.E * τ)) ^ N • (W * X'.map bk.iS)
structure Height {K : FinExt l} {bk : BK K} {d : ℕ} {ρ : ↥(GK K) → Matrix (Fin d) (Fin d) ℤ_[l]} {τ : Ainf l}
    (s : Seed bk d ρ τ) where

  Y : Matrix (Fin d) (Fin d) (Ainf l)
  unit : IsUnit (Y.map (inclW l))

  Z : Matrix (Fin d) (Fin d) (bk.DS bk.ρ₀)
  Z_unit : IsUnit Z
  W_mul : ∀ i : bk.DS bk.ρ₀ →+* bk.DA bk.ρ₀, IsDiscMap bk.ev i → s.W * Z.map i = Y.map bk.iA

  a : ℕ

  b : ℕ

  A : Matrix (Fin d) (Fin d) bk.S

  A' : Matrix (Fin d) (Fin d) bk.S
  A_mul : A * A' = bk.E ^ b • (1 : Matrix (Fin d) (Fin d) bk.S)
  φ : bk.ev bk.E ^ a • Y.map WittVector.frobenius = Y * A.map bk.ev
def Strat.unit {K : FinExt l} (bk : BK K) (d : ℕ) : Strat bk d where
  a := 0
  b := 0
  A := 1
  A' := 1
  A_mul := by simp
  ε _ _ := 1
  ε_refl _ := rfl
  ε_trans _ _ _ := mul_one _
  ε_nat k _ _ := Matrix.map_one _ (map_zero _) (map_one _)
  ε_φ f g := by
    rw [pow_zero, pow_zero, Matrix.map_one _ (map_zero _) (map_one _), Matrix.map_one _ (map_zero _) (map_one _),
      Matrix.map_one _ (map_zero _) (map_one _)]
end GlobalTheory.BSP


