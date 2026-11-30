-- Prove2me | Definitions.hex_f6.hex_97.Def_Development_AbelianVarietyTheory_BlockTheory_TorsionBlocks_PolarLatticePairs
-- name    : Development_AbelianVarietyTheory_BlockTheory_TorsionBlocks_PolarLatticePairs
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-28T10:40:13.872088+00:00
-- url     : https://prove2.me/theorems/f6979c90-03c8-45bf-87dc-33a7ec999003
-- title:
--   Polar Lattice Pairs
-- statement:
--   Definitions and structural lemmas for Polar Lattice Pairs, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/TorsionBlocks/PolarLatticePairs.lean

import Mathlib
import Definitions.hex_0f.hex_1e.Def_Formalism_SharpRestriction_GlobalSchurBounds_StandardLatticesGL3
import Theorems.hex_a0.hex_26.Thm_Formalism_BasicNotions_DGamDef_one
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_ef.hex_5e.Thm_Formalism_GradedWeylDivisibility_CoeffHom_one
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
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
namespace GlobalTheory.IndefiniteRowSideFullHecke.PolarLatticePairs
open NumberField IsDedekindDomain Formalism.BasicNotions Classical Formalism.MainNotions Formalism.MainNotions.TaylorLogMetric Formalism.MainNotions.StandardLatticesGL3
open scoped Pointwise
def ratPts (D : D7) (N : ℕ) : Subgroup (GA D N) where
  carrier := {g | (∃ γ, IsRat D (g : GL (Fin N) (AE D)) γ) ∧
    ∃ γ, IsRat D ((g : GL (Fin N) (AE D))⁻¹) γ}
  one_mem' := by
    refine ⟨⟨1, ?_⟩, ⟨1, ?_⟩⟩ <;> simp [IsRat]
  mul_mem' := by
    rintro g h ⟨⟨γ, hγ⟩, ⟨γ', hγ'⟩⟩ ⟨⟨η, hη⟩, ⟨η', hη'⟩⟩
    unfold IsRat at *
    refine ⟨⟨γ * η, ?_⟩, ⟨η' * γ', ?_⟩⟩
    · rw [Subgroup.coe_mul, Units.val_mul, hγ, hη, Matrix.map_mul]
    · rw [Subgroup.coe_mul, mul_inv_rev, Units.val_mul, hγ', hη', Matrix.map_mul]
  inv_mem' := by
    rintro g ⟨h₁, h₂⟩
    exact ⟨by simpa using h₂, by simpa using h₁⟩
theorem mul_entry_mem (D : D7) {N : ℕ} {A B : Matrix (Fin N) (Fin N) (AE D)}
    (hA : ∀ i j, A i j ∈ OhE D) (hB : ∀ i j, B i j ∈ OhE D) (i j : Fin N) : (A * B) i j ∈ OhE D := by
  rw [Matrix.mul_apply]
  exact Subring.sum_mem _ fun l _ => Subring.mul_mem _ (hA i l) (hB l j)
def intPts (D : D7) (N : ℕ) : Subgroup (GA D N) where
  carrier := {g | IntG D (g : GL (Fin N) (AE D))}
  one_mem' := by
    intro i j
    constructor
    · simp only [OneMemClass.coe_one, Units.val_one, Matrix.one_apply]
      split_ifs
      · exact Subring.one_mem _
      · exact Subring.zero_mem _
    · simp only [OneMemClass.coe_one, inv_one, Units.val_one, Matrix.one_apply]
      split_ifs
      · exact Subring.one_mem _
      · exact Subring.zero_mem _
  mul_mem' := by
    intro g h hg hh i j
    constructor
    · rw [Subgroup.coe_mul, Units.val_mul]
      exact mul_entry_mem D (fun i j => (hg i j).1) (fun i j => (hh i j).1) i j
    · rw [Subgroup.coe_mul, mul_inv_rev, Units.val_mul]
      exact mul_entry_mem D (fun i j => (hh i j).2) (fun i j => (hg i j).2) i j
  inv_mem' := by
    intro g hg i j
    constructor
    · rw [Subgroup.coe_inv]; exact (hg i j).2
    · rw [Subgroup.coe_inv, inv_inv]; exact (hg i j).1
def idHat (D : D7) (𝔮 : Ideal (𝓞 D.host.E)) : AddSubgroup (AE D) :=
  AddSubgroup.closure {y | ∃ b ∈ 𝔮, ∃ s ∈ OhE D, y = inc D (b : D.host.E) * s}
theorem idHat_mul (D : D7) {𝔮 : Ideal (𝓞 D.host.E)} {y r : AE D} (hy : y ∈ idHat D 𝔮) (hr : r ∈ OhE D) :
    y * r ∈ idHat D 𝔮 := by
  induction hy using AddSubgroup.closure_induction with
  | mem y h =>
    obtain ⟨b, hb, s, hs, rfl⟩ := h
    exact AddSubgroup.subset_closure ⟨b, hb, s * r, Subring.mul_mem _ hs hr, mul_assoc _ _ _⟩
  | zero => rw [zero_mul]; exact AddSubgroup.zero_mem _
  | add x y _ _ h₁ h₂ => rw [add_mul]; exact AddSubgroup.add_mem _ h₁ h₂
  | neg x _ h => rw [neg_mul]; exact AddSubgroup.neg_mem _ h
def BlockMod (D : D7) {N : ℕ} (𝔮 : Ideal (𝓞 D.host.E)) (I : Finset (Fin N))
    (A : Matrix (Fin N) (Fin N) (AE D)) : Prop :=
  ∀ i ∉ I, ∀ j ∈ I, A i j ∈ idHat D 𝔮
theorem BlockMod.mul (D : D7) {N : ℕ} {𝔮 : Ideal (𝓞 D.host.E)} {I : Finset (Fin N)}
    {A B : Matrix (Fin N) (Fin N) (AE D)} (hA : ∀ i j, A i j ∈ OhE D) (hB : ∀ i j, B i j ∈ OhE D)
    (h₁ : BlockMod D 𝔮 I A) (h₂ : BlockMod D 𝔮 I B) : BlockMod D 𝔮 I (A * B) := by
  intro i hi j hj
  rw [Matrix.mul_apply]
  refine AddSubgroup.sum_mem _ fun l _ => ?_
  by_cases hl : l ∈ I
  · exact idHat_mul D (h₁ i hi l hl) (hB l j)
  · rw [mul_comm]; exact idHat_mul D (h₂ l hl j hj) (hA i l)
theorem BlockMod.one (D : D7) {N : ℕ} (𝔮 : Ideal (𝓞 D.host.E)) (I : Finset (Fin N)) :
    BlockMod D 𝔮 I 1 := by
  intro i hi j hj
  have : i ≠ j := fun h => hi (h ▸ hj)
  rw [Matrix.one_apply_ne this]
  exact AddSubgroup.zero_mem _
def levelJ (D : D7) {N : ℕ} (𝔮 : Ideal (𝓞 D.host.E)) (I : Finset (Fin N)) : Subgroup (GA D N) where
  carrier := {h | h ∈ intPts D N ∧
    BlockMod D 𝔮 I ((h : GL (Fin N) (AE D)) : Matrix (Fin N) (Fin N) (AE D)) ∧
    BlockMod D 𝔮 I (((h : GL (Fin N) (AE D))⁻¹ : GL (Fin N) (AE D)) : Matrix (Fin N) (Fin N) (AE D))}
  one_mem' := ⟨one_mem _, by simpa using BlockMod.one D 𝔮 I, by simpa using BlockMod.one D 𝔮 I⟩
  mul_mem' := by
    rintro g h ⟨hg, g₁, g₂⟩ ⟨hh, h₁, h₂⟩
    refine ⟨mul_mem hg hh, ?_, ?_⟩
    · rw [Subgroup.coe_mul, Units.val_mul]
      exact BlockMod.mul D (fun i j => (hg i j).1) (fun i j => (hh i j).1) g₁ h₁
    · rw [Subgroup.coe_mul, mul_inv_rev, Units.val_mul]
      exact BlockMod.mul D (fun i j => (hh i j).2) (fun i j => (hg i j).2) h₂ g₂
  inv_mem' := by
    rintro g ⟨hg, g₁, g₂⟩
    refine ⟨inv_mem hg, ?_, ?_⟩
    · rw [Subgroup.coe_inv]; exact g₂
    · rw [Subgroup.coe_inv, inv_inv]; exact g₁
abbrev Cls (D : D7) {N : ℕ} (J : Subgroup (GA D N)) : Type :=
  DoubleCoset.Quotient (ratPts D N : Set (GA D N)) (J : Set (GA D N))
def stab (D : D7) {N : ℕ} (J : Subgroup (GA D N)) (x : GA D N) : Subgroup (GA D N) :=
  ratPts D N ⊓ J.map (MulAut.conj x).toMonoidHom
def classSum (D : D7) {N : ℕ} (J : Subgroup (GA D N)) {M : Type} [Field M] (φ : GA D N → M) : M :=
  ∑ᶠ x : Cls D J, ((Nat.card (stab D J x.out) : ℕ) : M)⁻¹ * φ x.out
abbrev RowSet (a d : ℕ) : Type := {s : Finset (Fin d) // s.card = a}
def minor (D : D7) {a d : ℕ} (τ : D.what₂.Tau) (s : RowSet a d) : MvPolynomial (GL3Theta.Idx D a d) ℂ :=
  Matrix.det (Matrix.of fun k j : Fin a =>
    (MvPolynomial.X (τ, s.1.orderEmbOfFin s.2 k, j) : MvPolynomial (GL3Theta.Idx D a d) ℂ))
abbrev Tup (D : D7) (a d : ℕ) (n : D.what₂.Tau → ℕ) : Type := (τ : D.what₂.Tau) → Fin (n τ) → RowSet a d
def minorProd (D : D7) {a d : ℕ} {n : D.what₂.Tau → ℕ} (T : Tup D a d n) : MvPolynomial (GL3Theta.Idx D a d) ℂ :=
  ∏ τ, ∏ k, minor D τ (T τ k)
def nabla (D : D7) (a d : ℕ) (n : D.what₂.Tau → ℕ) : Submodule ℤ (MvPolynomial (GL3Theta.Idx D a d) ℂ) :=
  Submodule.span ℤ (Set.range (minorProd D (a := a) (d := d) (n := n)))
def gNormSq (D : D7) {a d : ℕ} {n : D.what₂.Tau → ℕ} (l : Tup D a d n → ℂ) : ℝ :=
  ∑ T, ‖l T‖ ^ 2
def coefLat (D : D7) (cc : Ideal (𝓞 D.host.K)) : Submodule (𝓞 D.host.E) D.host.E :=
  Submodule.span (𝓞 D.host.E) {t | ∃ c ∈ cc, ∃ m ∈ (D.host.AA0 : Submodule (𝓞 D.host.E) D.host.E),
    t = ((c : D.host.K) : D.host.E) * m}
def matIn (D : D7) (a d : ℕ) (A : Submodule (𝓞 D.host.E) D.host.E) :
    AddSubgroup (Matrix (Fin d) (Fin a) D.host.E) where
  carrier := {z | ∀ i j, z i j ∈ A}
  zero_mem' := fun _ _ => A.zero_mem
  add_mem' := fun h₁ h₂ i j => A.add_mem (h₁ i j) (h₂ i j)
  neg_mem' := fun h i j => A.neg_mem (h i j)
def polarLat (D : D7) (cc : Ideal (𝓞 D.host.K)) (𝔮 : Ideal (𝓞 D.host.E)) : Submodule (𝓞 D.host.E) D.host.E where
  carrier := {t | ∀ b ∈ 𝔮, D.host.conj (b : D.host.E) * t ∈ 𝔮 • coefLat D cc}
  zero_mem' := fun b _ => by simp
  add_mem' := fun h₁ h₂ b hb => by rw [mul_add]; exact Submodule.add_mem _ (h₁ b hb) (h₂ b hb)
  smul_mem' := fun r t h b hb => by
    rw [mul_smul_comm]; exact Submodule.smul_mem _ r (h b hb)
abbrev lat0 (D : D7) (cc : Ideal (𝓞 D.host.K)) (a d : ℕ) : AddSubgroup (Matrix (Fin d) (Fin a) D.host.E) :=
  matIn D a d (coefLat D cc)
abbrev latQ (D : D7) (cc : Ideal (𝓞 D.host.K)) (a d : ℕ) (𝔮 : Ideal (𝓞 D.host.E)) :
    AddSubgroup (Matrix (Fin d) (Fin a) D.host.E) :=
  matIn D a d (𝔮 • coefLat D cc)
abbrev latPolar (D : D7) (cc : Ideal (𝓞 D.host.K)) (a d : ℕ) (𝔮 : Ideal (𝓞 D.host.E)) :
    AddSubgroup (Matrix (Fin d) (Fin a) D.host.E) :=
  matIn D a d (polarLat D cc 𝔮)
def fourier (D : D7) (cc : Ideal (𝓞 D.host.K)) (δ : ℂ) {a d : ℕ} (𝔮 : Ideal (𝓞 D.host.E))
    (Φ : lat0 D cc a d → ℂ) (y : Matrix (Fin d) (Fin a) D.host.E) : ℂ :=
  ((Ideal.absNorm 𝔮 : ℂ) ^ (a * d))⁻¹ *
    ∑ᶠ x : lat0 D cc a d ⧸ (latQ D cc a d 𝔮).addSubgroupOf (lat0 D cc a d),
      Φ x.out * (kap D (tor0 D cc δ)
        (pt D (tor0 D cc δ) δ ((x.out : lat0 D cc a d) : Matrix (Fin d) (Fin a) D.host.E))
        (pt D (tor0 D cc δ) δ y))⁻¹
def xiVec (D : D7) (cc : Ideal (𝓞 D.host.K)) (δ : ℂ) {a d : ℕ} (𝔮 : Ideal (𝓞 D.host.E))
    (Φ : lat0 D cc a d → ℂ) (e0 : VC D a d → ℂ) : VC D a d → ℂ :=
  fun w => ∑ᶠ y : latPolar D cc a d 𝔮 ⧸ (latQ D cc a d 𝔮).addSubgroupOf (latPolar D cc a d 𝔮),
    fourier D cc δ 𝔮 Φ ((y.out : latPolar D cc a d 𝔮) : Matrix (Fin d) (Fin a) D.host.E) *
      Wd D (tor0 D cc δ)
        (pt D (tor0 D cc δ) δ ((y.out : latPolar D cc a d 𝔮) : Matrix (Fin d) (Fin a) D.host.E)) e0 w
def levelIdeal (D : D7) (S : Finset (HeightOneSpectrum (𝓞 D.host.E))) (c : S → ℕ) : Ideal (𝓞 D.host.E) :=
  ∏ P : S, (P : HeightOneSpectrum (𝓞 D.host.E)).asIdeal ^ c P
def withConj (D : D7) (𝔮 : Ideal (𝓞 D.host.E)) : Ideal (𝓞 D.host.E) := 𝔮 * ((D.host.conj : _) • 𝔮)
def TrivMod (D : D7) {N : ℕ} (χ : HeckeU D N) (𝔪 : Ideal (𝓞 D.host.E)) : Prop :=
  ∀ u, IntU D u → (u : AE D) - 1 ∈ idHat D 𝔪 → χ.f u = 1
def UnrOutside (D : D7) {N : ℕ} (χ : HeckeU D N) (𝔪 : Ideal (𝓞 D.host.E)) : Prop :=
  ∀ u, IntU D u → (∀ k : ℕ, (u : AE D) - 1 ∈ idHat D (𝔪 ^ k)) → χ.f u = 1
def ModLeOneAll (x : ℂ) : Prop := ∃ h : x ∈ Qbar, ∀ σ : Qbar →+* ℂ, ‖σ ⟨x, h⟩‖ ≤ 1
structure PairDatum (D : D7) where

  cc : Ideal (𝓞 D.host.K)
  δ : ℂ
  crv : Crv D cc δ
  t0 : ℂ
  isT0 : GL3Theta.IsTwoTorsionPointUnkilled D (lamOf D cc δ) t0

  a : ℕ
  d : ℕ
  a_le : a ≤ d
  d_even : Even d

  e0 : VC D a d → ℂ
  isOddE0 : oddE0 D cc δ t0 a d e0

  W : WeilO D cc δ a d e0

  n : D.what₂.Tau → ℕ
  weight : ∀ τ, 2 * (n τ : ℤ) = W.ep' * W.chV'.n τ - (d : ℤ)

  S : Finset (HeightOneSpectrum (𝓞 D.host.E))
  c : S → ℕ
  c_pos : ∀ P, 1 ≤ c P

  split : ∀ P ∈ S, ∀ P' ∈ S, (D.host.conj : _) • P.asIdeal ≠ P'.asIdeal

  splitK : ∀ P ∈ S, ∀ p : ℕ, p.Prime → (p : 𝓞 D.host.E) ∈ P.asIdeal →
    p = 2 ∨ jacobiSym (-(D.host.d : ℤ)) p = 1

  addUnr : ∀ P ∈ S, ∀ p : ℕ, p.Prime → (p : 𝓞 D.host.E) ∈ P.asIdeal →
    Nat.Coprime (Ideal.absNorm cc) p ∧ ¬ (p : ℤ) ∣ NumberField.discr D.host.E

  unr : UnrOutside D W.chV (withConj D (levelIdeal D S c))
  unr' : UnrOutside D W.chV' (withConj D (levelIdeal D S c))

  Φ : S → lat0 D cc a d → ℂ
  Φ_inv : ∀ (P : S) (x x' : lat0 D cc a d),
    (x : Matrix (Fin d) (Fin a) D.host.E) - (x' : Matrix (Fin d) (Fin a) D.host.E) ∈
      latQ D cc a d ((P : HeightOneSpectrum (𝓞 D.host.E)).asIdeal ^ c P) → Φ P x = Φ P x'
  Φ_val : ∀ P x, ModLeOneAll (Φ P x)

  what₂ : RowSet a d

  fixK : ∀ k ∈ intPts D a,
    W.Om k 1 (xiVec D cc δ (levelIdeal D S c) (fun x => ∏ P, Φ P x) e0) =
      xiVec D cc δ (levelIdeal D S c) (fun x => ∏ P, Φ P x) e0

  eigenJ : ∀ j ∈ levelJ D (levelIdeal D S c) what₂.1, ∃ (ζ : ℂ) (m : ℕ), 0 < m ∧ ζ ^ m = 1 ∧
    W.Om 1 j (xiVec D cc δ (levelIdeal D S c) (fun x => ∏ P, Φ P x) e0) =
      ζ • xiVec D cc δ (levelIdeal D S c) (fun x => ∏ P, Φ P x) e0
namespace PairDatum
variable {D : D7} (X : PairDatum D)
def ideal : Ideal (𝓞 D.host.E) := levelIdeal D X.S X.c
def level : ℕ := Ideal.absNorm X.ideal
def F : VC D X.a X.d → ℂ := xiVec D X.cc X.δ X.ideal (fun x => ∏ P, X.Φ P x) X.e0
def J : Subgroup (GA D X.d) := levelJ D X.ideal X.what₂.1
def zPoly (h : GA D X.d) (P : nabla D X.a X.d X.n) : ℂ :=
  classSum D (intPts D X.a) fun x =>
    GL3Theta.applyAt0 D (P : MvPolynomial (GL3Theta.Idx D X.a X.d) ℂ) (X.W.Om x h X.F)
def z (h : GA D X.d) (T : Tup D X.a X.d X.n) : ℂ :=
  X.zPoly h ⟨minorProd D T, Submodule.subset_span ⟨T, rfl⟩⟩
def normSq : ℝ := classSum D X.J fun h => gNormSq D (X.z h)
def normSqConj (s : ℂ →+* ℂ) : ℝ := classSum D X.J fun h => gNormSq D fun T => s (X.z h T)
def IsStandard : Prop :=
  (∀ 𝔪 : Ideal (𝓞 D.host.E), 𝔪 ≠ ⊥ → (TrivMod D X.W.chV' 𝔪 ↔ 𝔪 ≤ withConj D X.ideal)) ∧
  ∀ (P : X.S) (x : lat0 D X.cc X.a X.d),
    (X.Φ P x ≠ 0 ↔
      (∀ i ∉ X.what₂.1, ∀ j, (x : Matrix (Fin X.d) (Fin X.a) D.host.E) i j ∈
        ((P : HeightOneSpectrum (𝓞 D.host.E)).asIdeal ^ X.c P) • coefLat D X.cc) ∧
      (P : HeightOneSpectrum (𝓞 D.host.E)).valuation D.host.E
        (((x : Matrix (Fin X.d) (Fin X.a) D.host.E).submatrix (X.what₂.1.orderEmbOfFin X.what₂.2) id).det) = 1) ∧
    (X.Φ P x ≠ 0 → ∃ m : ℕ, 0 < m ∧ X.Φ P x ^ m = 1)
end PairDatum
example (D : D7) {a d : ℕ} (l : Tup D a d (fun _ => 0) → ℂ) :
    gNormSq D l = ‖l (fun _ k => k.elim0)‖ ^ 2 := by
  unfold gNormSq
  refine Finset.sum_eq_single _ (fun T _ hT => absurd ?_ hT) (fun h => absurd (Finset.mem_univ _) h)
  funext τ k; exact k.elim0
end GlobalTheory.IndefiniteRowSideFullHecke.PolarLatticePairs


