-- Prove2me | Definitions.hex_74.hex_15.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_ZetaPhiBranchOperator
-- name    : Development_AbelianVarietyTheory_BlockTheory_DivisorBase_ZetaPhiBranchOperator
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-28T19:54:32.448216+00:00
-- url     : https://prove2.me/theorems/741537fe-e78f-5ab0-8c91-6d15f13ccc90
-- title:
--   Zeta Phi Branch Operator
-- statement:
--   Definitions and structural lemmas for Zeta Phi Branch Operator, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/DivisorBase/ZetaPhiBranchOperator.lean

import Mathlib
import Definitions.hex_8c.hex_86.Def_Formalism_LocalToGlobal_Columns_CoefModB
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_37.hex_cb.Thm_Formalism_L2_DIV_pairingBNondegenerate_holds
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
open MvPolynomial NumberField
open Formalism.BasicNotions Formalism.L2.DIV
noncomputable section
namespace GlobalTheory.IndefiniteRowSideFullHecke.InterlacingNumerators
section Numbers
variable {n : ℕ}
def Interlace (lam : DomWeight (n + 1)) (sg : DomWeight n) : Prop :=
  ∀ i : Fin n, lam.w i.succ ≤ sg.w i ∧ sg.w i ≤ lam.w i.castSucc
def EqualLast (lam : DomWeight (n + 1)) (sg : DomWeight n) : Prop :=
  ∀ i : Fin n, i.val + 1 = n → sg.w i = lam.w (Fin.last n)
def aNum (lam : DomWeight (n + 1)) (sg : DomWeight n) (i : Fin n) : ℕ := (sg.w i - lam.w i.succ).toNat
def bNum (lam : DomWeight (n + 1)) (sg : DomWeight n) (i : Fin n) : ℕ := (lam.w i.castSucc - sg.w i).toNat
def dZero (lam : DomWeight (n + 1)) (sg : DomWeight n) : ℤ := ∑ i : Fin n, (sg.w i - lam.w i.succ)
def rangeSet (lam : DomWeight (n + 1)) (sg : DomWeight n) (i : Fin n) : Finset ℤ :=
  Finset.Icc (lam.w i.succ) (min (lam.w i.castSucc) (lam.w i.succ + dZero lam sg))
def degDiff (lam : DomWeight (n + 1)) (sg : DomWeight n) : ℤ := ∑ i, lam.w i - ∑ i, sg.w i
end Numbers
section Capelli
variable (K : Type) [Field K] (n : ℕ)
def eOp (i j : Fin (n + 1)) : Module.End K (MvPolynomial (Fin (n + 1) × Fin (n + 1)) K) :=
  ∑ s : Fin (n + 1), (LinearMap.mulLeft K (X (i, s) : MvPolynomial (Fin (n + 1) × Fin (n + 1)) K)) ∘ₗ
    (pderiv (j, s) : Derivation K (MvPolynomial (Fin (n + 1) × Fin (n + 1)) K) _).toLinearMap
def fOp (u : ℤ) (i j : Fin n) : Module.End K (MvPolynomial (Fin (n + 1) × Fin (n + 1)) K) :=
  (if i = j then (u + ((j.val : ℤ) + 1)) • (1 : Module.End K (MvPolynomial (Fin (n + 1) × Fin (n + 1)) K)) else 0) -
    eOp K n i.castSucc j.castSucc
def capelli (u : ℤ) : Module.End K (MvPolynomial (Fin (n + 1) × Fin (n + 1)) K) :=
  ∑ p : Equiv.Perm (Fin n), ((Equiv.Perm.sign p : ℤˣ) : ℤ) • (List.ofFn fun j : Fin n => fOp K n u (p j) j).prod
variable {n}
def zOp (lam : DomWeight (n + 1)) (sg : DomWeight n) : Module.End K (MvPolynomial (Fin (n + 1) × Fin (n + 1)) K) :=
  (List.ofFn fun i : Fin n =>
    ((((rangeSet lam sg i).erase (sg.w i)).toList).map fun v =>
      capelli K n (v - lam.w (Fin.last n) - ((i.val : ℤ) + 1))).prod).prod
end Capelli
section Tensors
variable (K : Type) [Field K] {n : ℕ}
abbrev Gen (lam : DomWeight (n + 1)) (sg : DomWeight n) : Type :=
  (∀ i : Fin n, Fin (aNum lam sg i) → Fin (i.val + 1) → Fin n) ×
    (∀ i : Fin n, Fin (bNum lam sg i) → Fin i.val → Fin n)
def piGen (lam : DomWeight (n + 1)) (sg : DomWeight n) (t : Gen lam sg) : MvPolynomial (Fin n × Fin n) K :=
  (∏ i : Fin n, ∏ k : Fin (aNum lam sg i), Formalism.GradedWeylDivisibility.initMinor K (t.1 i k) (Nat.succ_le_of_lt i.isLt)) *
    ∏ i : Fin n, ∏ k : Fin (bNum lam sg i), Formalism.GradedWeylDivisibility.initMinor K (t.2 i k) i.isLt.le
def phiGen (lam : DomWeight (n + 1)) (sg : DomWeight n) (t : Gen lam sg) :
    MvPolynomial (Fin (n + 1) × Fin (n + 1)) K :=
  (∏ i : Fin n, ∏ k : Fin (aNum lam sg i),
      Formalism.GradedWeylDivisibility.initMinor K (fun r => (t.1 i k r).castSucc) (Nat.succ_le_succ i.isLt.le)) *
    ∏ i : Fin n, ∏ k : Fin (bNum lam sg i),
      Formalism.GradedWeylDivisibility.initMinor K (s := i.val + 1)
        (Fin.snoc (α := fun _ => Fin (n + 1)) (fun r : Fin i.val => (t.2 i k r).castSucc) (Fin.last n))
        (Nat.succ_le_succ i.isLt.le)
variable {ι : Type} [Fintype ι]
def piAll (lam : ι → DomWeight (n + 1)) (sg : ι → DomWeight n) :
    ((∀ τ, Gen (lam τ) (sg τ)) →₀ K) →ₗ[K] Pol K ι n :=
  Finsupp.linearCombination K fun t => ten fun τ => piGen K (lam τ) (sg τ) (t τ)
def zPhiAll (lam : ι → DomWeight (n + 1)) (sg : ι → DomWeight n) :
    ((∀ τ, Gen (lam τ) (sg τ)) →₀ K) →ₗ[K] Pol K ι (n + 1) :=
  Finsupp.linearCombination K fun t => ten fun τ => zOp K (lam τ) (sg τ) (phiGen K (lam τ) (sg τ) (t τ))
end Tensors
section Maps
theorem exists_section {K V W : Type} [Field K] [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
    (f : V →ₗ[K] W) : ∃ g : W →ₗ[K] V, ∀ v, f (g (f v)) = f v := by
  obtain ⟨s, hs⟩ := f.rangeRestrict.exists_rightInverse_of_surjective f.range_rangeRestrict
  obtain ⟨g, hg⟩ := s.exists_extend
  refine ⟨g, fun v => ?_⟩
  have h1 : g (f v) = s (f.rangeRestrict v) := LinearMap.congr_fun hg (f.rangeRestrict v)
  have h2 := congrArg Subtype.val (LinearMap.congr_fun hs (f.rangeRestrict v))
  rw [h1]
  simpa using h2
variable (K : Type) [Field K] {n : ℕ} {ι : Type} [Fintype ι]
def branch (lam : ι → DomWeight (n + 1)) (sg : ι → DomWeight n) : VV K sg →ₗ[K] Pol K ι (n + 1) :=
  zPhiAll K lam sg ∘ₗ (exists_section (piAll K lam sg)).choose ∘ₗ (VV K sg).subtype
instance finiteVV (lam : ι → DomWeight n) : Module.Finite K (VV K lam) := Module.Finite.of_basis (bVV K lam)
variable [CharZero K]
def branchT (lam : ι → DomWeight (n + 1)) (sg : ι → DomWeight n) : VV K lam →ₗ[K] VV K sg :=
  (LinearMap.BilinForm.toDual (pairBK (K := K) sg) (pairingBNondegenerate_holds K ι n sg)).symm.toLinearMap ∘ₗ
    (branch K lam sg).dualMap ∘ₗ pairB lam ∘ₗ (VV K lam).subtype
variable {K}
def pTilde (lam : ι → DomWeight (n + 1)) (sg : ι → DomWeight n) (t : ι → K) : VV K lam →ₗ[K] VV K sg :=
  (∏ τ, t τ ^ (-degDiff (lam τ) (sg τ))) • branchT K lam sg
end Maps
section Statement
def extLat {K : Type} [Field K] [NumberField K] {n : ℕ} (M : Submodule (𝓞 K) (Fin n → K)) (t : K) :
    Submodule (𝓞 K) (Fin (n + 1) → K) :=
  M.comap (LinearMap.funLeft (𝓞 K) K Fin.castSucc) ⊓
    (Submodule.span (𝓞 K) {t}).comap (LinearMap.proj (Fin.last n))
def PTildeIntegral : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (ι : Type) [Fintype ι] (n : ℕ)
    (lam : ι → DomWeight (n + 1)) (sg : ι → DomWeight n),
    (∀ τ, Interlace (lam τ) (sg τ)) → (∀ τ, EqualLast (lam τ) (sg τ)) →
    ∀ (M : ι → Submodule (𝓞 K) (Fin n → K)), (∀ τ, Submodule.IsLattice K (M τ)) →
    ∀ (t : ι → K), (∀ τ, t τ ≠ 0) →
    ∀ x : VV K lam, x ∈ delK lam (fun τ => extLat (M τ) (t τ)) → pTilde lam sg t x ∈ delK sg M
end Statement
example (K : Type) [Field K] (lam : DomWeight 1) (sg : DomWeight 0) (t : Gen lam sg) :
    zOp K lam sg = 1 ∧ piGen K lam sg t = 1 ∧ phiGen K lam sg t = 1 ∧ degDiff lam sg = lam.w 0 := by
  simp [zOp, piGen, phiGen, degDiff]
example (K : Type) [Field K] (ι : Type) [Fintype ι] (lam : ι → DomWeight 1) (sg : ι → DomWeight 0) :
    LinearMap.ker (piAll K lam sg) ≤ LinearMap.ker (zPhiAll K lam sg) := by
  have h1 : ∀ t, piAll K lam sg t = C (t.sum fun _ c => c) := by
    intro t
    simp [piAll, piGen, ten, Finsupp.linearCombination_apply, Finsupp.sum, smul_eq_C_mul]
  have h2 : ∀ t, zPhiAll K lam sg t = C (t.sum fun _ c => c) := by
    intro t
    simp [zPhiAll, zOp, phiGen, ten, Finsupp.linearCombination_apply, Finsupp.sum, smul_eq_C_mul]
  intro t ht
  rw [LinearMap.mem_ker, h1, C_eq_zero] at ht
  rw [LinearMap.mem_ker, h2, ht, C_0]
example (K : Type) [Field K] (u : ℤ) :
    capelli K 1 u (X (0, 0)) = u • (X (0, 0) : MvPolynomial (Fin 2 × Fin 2) K) := by
  simp [capelli, fOp, eOp, Fin.sum_univ_two, pderiv_X, Pi.single_apply, add_mul]
end GlobalTheory.IndefiniteRowSideFullHecke.InterlacingNumerators


