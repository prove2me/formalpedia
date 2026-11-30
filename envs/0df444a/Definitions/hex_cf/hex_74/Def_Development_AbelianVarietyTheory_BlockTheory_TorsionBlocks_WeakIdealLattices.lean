-- Prove2me | Definitions.hex_cf.hex_74.Def_Development_AbelianVarietyTheory_BlockTheory_TorsionBlocks_WeakIdealLattices
-- name    : Development_AbelianVarietyTheory_BlockTheory_TorsionBlocks_WeakIdealLattices
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-27T17:55:30.85405+00:00
-- url     : https://prove2.me/theorems/cf7469f1-ffda-53f0-bff9-15b4e43c846a
-- title:
--   Weak Ideal Lattices
-- statement:
--   Definitions and structural lemmas for Weak Ideal Lattices, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/TorsionBlocks/WeakIdealLattices.lean

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_b8.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_DataNLoc
import Definitions.hex_d0.hex_e7.Def_Formalism_WeaklyAdmissibleFiltrations_StatementTor
import Definitions.hex_60.hex_6f.Def_Formalism_GaloisCohomology_LocalTateDualityK
import Definitions.hex_5c.hex_d0.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocCoh
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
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
namespace GlobalTheory.IndefiniteRowSideFullHecke.LevelConstants
open Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations TensorProduct
variable {l : ℕ} [Fact l.Prime]
theorem exists_pow_ge (l : ℕ) [Fact l.Prime] (H₀ : ℕ) : ∃ n : ℕ, H₀ ≤ l ^ n * (l - 1) := by
  have hl : 1 < l := (Fact.out : l.Prime).one_lt
  refine ⟨H₀, (Nat.lt_pow_self hl).le.trans (Nat.le_mul_of_pos_right _ (by omega))⟩
def nZero (l : ℕ) [Fact l.Prime] (H₀ : ℕ) : ℕ := Nat.find (exists_pow_ge l H₀)
def levelM (l : ℕ) [Fact l.Prime] (s M₀ h₀ : ℕ) : ℕ := 2 * s + nZero l (M₀ + h₀) + 1
def cZero (l : ℕ) (m : ℕ) (U : Finset ℤ) : ℕ := 2 + ∑ u ∈ U, (m + padicValInt l u)
theorem finiteDimensional_Ks (K : FinExt l) (s : ℕ) : FiniteDimensional ℚ_[l] ↥(Ks K s) := by
  classical
  haveI : FiniteDimensional ℚ_[l] ↥K.1 := K.2
  haveI : FiniteDimensional ℚ_[l] ↥(K0 K) :=
    FiniteDimensional.of_injective
      (IntermediateField.inclusion (inf_le_left : K0 K ≤ K.1)).toLinearMap
      (IntermediateField.inclusion_injective (inf_le_left : K0 K ≤ K.1))
  have hpos : 0 < l ^ s := pow_pos (Fact.out : l.Prime).pos s
  haveI : Finite {x : Om l | x ^ (l ^ s) = 1} := by
    refine Set.Finite.to_subtype ((Polynomial.nthRoots (l ^ s) (1 : Om l)).toFinset.finite_toSet.subset ?_)
    intro x hx
    simpa [Polynomial.mem_nthRoots hpos] using hx
  haveI : FiniteDimensional ℚ_[l]
      ↥(IntermediateField.adjoin ℚ_[l] {x : Om l | x ^ (l ^ s) = 1}) :=
    IntermediateField.finiteDimensional_adjoin fun x _ => Algebra.IsIntegral.isIntegral x
  exact IntermediateField.finiteDimensional_sup _ _
def KsFin (K : FinExt l) (s : ℕ) : FinExt l := ⟨Ks K s, finiteDimensional_Ks K s⟩
def InGKs (K : FinExt l) (s : ℕ) (g : ↥(GK K)) : Prop := (g : GQ l) ∈ GK (KsFin K s)
def InH (K : FinExt l) (g : ↥(GK K)) : Prop :=
  ∀ (j : ℕ) (x : Om l), x ^ (l ^ j) = 1 → (g : GQ l) x = x
section Ring
variable {P : LocPrime l} (AI : LocAinf l P)
def piS (s : ℕ) : Ainf l := WittVector.teichmuller l (AI.εroot s) - 1
def polyW (K : FinExt l) (s : ℕ) : Subalgebra ℤ_[l] (Ainf l) :=
  Algebra.adjoin ℤ_[l] (insert (piS AI s)
    {a | ∃ x : OCb l, x ^ (l ^ Module.finrank ℚ_[l] ↥(K0 K)) = x ∧ a = WittVector.teichmuller l x})
def weakIdeal (s : ℕ) : Ideal (Ainf l) := Ideal.span {((l : ℕ) : Ainf l), piS AI s}
def ringAs (K : FinExt l) (s : ℕ) : Subalgebra ℤ_[l] (Ainf l) where
  carrier := {a | ∀ r : ℕ, ∃ b ∈ polyW AI K s, a - b ∈ weakIdeal AI s ^ r}
  mul_mem' := by
    intro a a' ha ha' r
    obtain ⟨b, hb, h⟩ := ha r
    obtain ⟨b', hb', h'⟩ := ha' r
    refine ⟨b * b', (polyW AI K s).mul_mem hb hb', ?_⟩
    have : a * a' - b * b' = a * (a' - b') + (a - b) * b' := by ring
    rw [this]
    exact Ideal.add_mem _ (Ideal.mul_mem_left _ _ h') (Ideal.mul_mem_right _ _ h)
  add_mem' := by
    intro a a' ha ha' r
    obtain ⟨b, hb, h⟩ := ha r
    obtain ⟨b', hb', h'⟩ := ha' r
    refine ⟨b + b', (polyW AI K s).add_mem hb hb', ?_⟩
    have : a + a' - (b + b') = (a - b) + (a' - b') := by ring
    rw [this]
    exact Ideal.add_mem _ h h'
  algebraMap_mem' := fun c _ =>
    ⟨algebraMap _ _ c, (polyW AI K s).algebraMap_mem c, by rw [sub_self]; exact Ideal.zero_mem _⟩
def InAs (K : FinExt l) (s : ℕ) (w : WCb l) : Prop := ∃ a ∈ ringAs AI K s, inclW l a = w
end Ring
section Generic
variable {G : Type} [Group G] [TopologicalSpace G] {Qp LL O : Type} [Field Qp] [Field LL]
  [Algebra Qp LL] [CommRing O] [Algebra O LL] [TopologicalSpace LL]
  {R : Type} [CommRing R] [Algebra O R]
def rsmul (T : LocLat G Qp LL O) (a : R) (x : TW R T) : TW R T := a • x
def osmul (T : LocLat G Qp LL O) (o : O) (x : TW R T) : TW R T :=
  TensorProduct.map (LinearMap.id : R →ₗ[O] R) (LinearMap.lsmul O ↥T.L.T o) x
end Generic
section Hyp
variable {K LL : FinExt l}
abbrev Lat (K LL : FinExt l) : Type 1 := LocLat ↥(GK K) ℚ_[l] ↥LL.1 ↥(OL LL)
abbrev TWC (T : Lat K LL) : Type := TW (RW LL) T
def wsmul (T : Lat K LL) (w : WCb l) (x : TWC T) : TWC T :=
  rsmul T ((1 : ↥(OL LL)) ⊗ₜ[ℤ_[l]] w : RW LL) x
def comb (T : Lat K LL) {r : ℕ} (n : Fin r → TWC T) (c : Fin r → WCb l) : TWC T :=
  ∑ i, wsmul T (c i) (n i)
variable {P : LocPrime l} (AI : LocAinf l P)
def actTWC (T : Lat K LL) (g : ↥(GK K)) : TWC T →ₗ[↥(OL LL)] TWC T :=
  TWact (AI.gRW LL (g : GQ l)) T g
def spanAs (s : ℕ) (T : Lat K LL) {r : ℕ} (n : Fin r → TWC T) : Set (TWC T) :=
  {x | ∃ c : Fin r → WCb l, (∀ i, InAs AI K s (c i)) ∧ x = comb T n c}
def IsWachBasis (s M₀ h₀ : ℕ) (T : Lat K LL) {r : ℕ} (n : Fin r → TWC T) : Prop :=
  Function.Bijective (comb T n) ∧
  (∀ g : ↥(GK K), InH K g → ∀ x ∈ spanAs AI s T n, actTWC AI T g x = x) ∧
  (∃ A A' : Matrix (Fin r) (Fin r) (WCb l), A * A' = 1 ∧ A' * A = 1 ∧
    (∀ i, TWmap (φRW LL) T (n i) = comb T n (A i)) ∧
    (∀ i j, InAs AI K s (inclW l AI.ξ ^ M₀ * A i j)) ∧
    (∀ i j, InAs AI K s (inclW l AI.ξ ^ h₀ * A' i j))) ∧
  (∀ g : ↥(GK K), InGKs K s g → ∀ x ∈ spanAs AI s T n, actTWC AI T g x ∈ spanAs AI s T n) ∧
  (∀ g : ↥(GK K), InGKs K s g → ∀ x ∈ spanAs AI s T n, ∃ y ∈ spanAs AI s T n,
    actTWC AI T g x - x = wsmul T (inclW l (piS AI s)) y) ∧
  (∀ (o : ↥(OL LL)), ∀ x ∈ spanAs AI s T n, osmul T o x ∈ spanAs AI s T n)
def IsJumpAll (P : LocPrime l) (T : Lat K LL) (u : ℤ) : Prop :=
  DdR (P.PD K) T.ρ ⊓ FilV (P.PD K) (LL := ↥LL.1) (V := T.V) (u + 1) ≠
    DdR (P.PD K) T.ρ ⊓ FilV (P.PD K) (LL := ↥LL.1) (V := T.V) u
def HypW (s : ℕ) (hK : K.1 ≤ Ks K s) (M₀ h₀ : ℕ) (T : Lat K LL) : Prop :=
  IsCrys (P.PD (KsFin K s))
    (T.ρ.comp (Subgroup.inclusion (GK_le (K := K) (K' := KsFin K s) hK))) ∧
  (∀ u : ℤ, IsJumpAll P T u → -(M₀ : ℤ) ≤ u ∧ u ≤ (h₀ : ℤ)) ∧
  ∃ (r : ℕ) (n : Fin r → TWC T), IsWachBasis AI s M₀ h₀ T n
open Classical in

def jumpsAt (P : LocPrime l) (T : Lat K LL) (τ : ↥K.1 →ₐ[ℚ_[l]] ↥LL.1) (M₀ h₀ : ℕ) : Finset ℤ :=
  (Finset.Icc (-(M₀ : ℤ)) (h₀ : ℤ)).filter fun u => IsJumpV (P.PD K) T.ρ τ u
end Hyp
def InvariantsKilledAt {P : LocPrime l} (AI : LocAinf l P) (K : FinExt l) (s : ℕ) (LL : FinExt l)
    (hK : K.1 ≤ Ks K s) : Prop :=
  ∀ (T : Lat K LL) (M₀ h₀ : ℕ) (τ : ↥K.1 →ₐ[ℚ_[l]] ↥LL.1),
    Nontrivial ↥T.L.T → HypW AI s hK M₀ h₀ T → ¬ IsJumpV (P.PD K) T.ρ τ 0 →
    ∀ x : T.V ⧸ T.L.T, (∀ g : ↥(GK K), actD T.L g x = x) →
      (l ^ cZero l (levelM l s M₀ h₀) (jumpsAt P T τ M₀ h₀) : ℕ) • x = 0
def InvariantsKilled (D : D7) : Prop :=
  ∀ (l : ℕ) [Fact l.Prime] (K : FinExt l) (s : ℕ) (LL : FinExt l) (h : Good K s LL),
    InvariantsKilledAt (D.locA l) K s LL h.2.2.1
def InvariantsKilledAllCoeff (D : D7) : Prop :=
  ∀ (l : ℕ) [Fact l.Prime] (K : FinExt l) (s : ℕ) (LL : FinExt l), 1 ≤ s → (l = 2 → 2 ≤ s) →
    ∀ hK : K.1 ≤ Ks K s, InvariantsKilledAt (D.locA l) K s LL hK
example : cZero 3 4 {-1} = 6 := by simp [cZero, padicValInt]
end GlobalTheory.IndefiniteRowSideFullHecke.LevelConstants


