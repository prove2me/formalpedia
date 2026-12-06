-- Prove2me | solution 1 for GlobalTheory.UnipMean.coord_surj
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-06T05:52:57.386205+00:00
-- url     : https://prove2.me/submissions/6d308495-cff0-40e9-adfa-4e13895341e0

import Mathlib
import Definitions.hex_58.hex_3b.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_AdjointIsotropicDecomposition
import Definitions.hex_d4.hex_dd.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_CovolOneIntegralAdd
import Definitions.hex_b7.hex_ed.Def_Development_AbelianVarietyTheory_Counterexamples_LevelGroupExamples_RightInvariantOfCovolume
import Definitions.hex_68.hex_22.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsotropicUnipotentRadicalsRationalCocompact
import Definitions.hex_b2.hex_36.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_AdelicUnitaryTopology
import Definitions.hex_40.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_UnipotentRadicalMeanEqVolumeMulRationalMean
import Theorems.hex_c8.hex_44.Thm_Formalism_L2_Theta_gram_det_ne
import Theorems.hex_ac.hex_95.Thm_GlobalTheory_MixModel_adj_add
import Theorems.hex_1d.hex_dc.Thm_GlobalTheory_MixModel_adj_adj
import Theorems.hex_5d.hex_53.Thm_GlobalTheory_MixModel_adj_gA
import Theorems.hex_b8.hex_de.Thm_GlobalTheory_MixModel_adj_mul
import Theorems.hex_53.hex_12.Thm_GlobalTheory_MixModel_adj_one
import Theorems.hex_1a.hex_7c.Thm_GlobalTheory_MixModel_adj_smul
import Theorems.hex_0a.hex_81.Thm_GlobalTheory_MixModel_adj_sub
import Theorems.hex_e5.hex_6f.Thm_GlobalTheory_MixModel_adj_zero
import Theorems.hex_e2.hex_a5.Thm_GlobalTheory_MixModel_cA_half
import Theorems.hex_87.hex_e6.Thm_GlobalTheory_MixModel_half_add_half
import Theorems.hex_dc.hex_7f.Thm_GlobalTheory_MixModel_mt_ofMat
import Theorems.hex_41.hex_af.Thm_GlobalTheory_MixModel_rat_zero
import Theorems.hex_e4.hex_54.Thm_GlobalTheory_UnipMean_exists_right_inv
import Theorems.hex_65.hex_e4.Thm_GlobalTheory_UnipMean_unit_aux
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false
set_option maxHeartbeats 4000000

section
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField Matrix
open scoped TensorProduct ContDiff Pointwise
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace GlobalTheory.MixModel
variable {D : D7}
local infixl:70 " ⬝ " => HMul.hMul
section Gram
variable (S : HSp D)
end Gram
end GlobalTheory.MixModel
end
end
section
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField Matrix
open scoped TensorProduct ContDiff Pointwise
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace GlobalTheory.MixModel
variable {D : D7}
local infixl:70 " ⬝ " => HMul.hMul
section Basic
variable {l m n : ℕ}
end Basic
end GlobalTheory.MixModel
end
end
section
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField Matrix
open scoped TensorProduct ContDiff Pointwise
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace GlobalTheory.MixModel
variable {D : D7}
local infixl:70 " ⬝ " => HMul.hMul
section Basic
variable {l m n : ℕ}
end Basic
end GlobalTheory.MixModel
end
end
section
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField Matrix
open scoped TensorProduct ContDiff Pointwise
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace GlobalTheory.MixModel
variable {D : D7}
local infixl:70 " ⬝ " => HMul.hMul
section Gram
variable (S : HSp D)
end Gram
end GlobalTheory.MixModel
end
end

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum MeasureTheory NumberField Matrix
open GlobalTheory.IndefiniteRowSideFullHecke.AdjointIsotropicDecomposition
open scoped GlobalTheory.MixModel
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.UnipMean
variable {D : D7}
open GlobalTheory.MixModel (rat gA giA half ofMat)
set_option maxHeartbeats 4000000
theorem solution (V V' : HSp D) {r s : ℕ} (C C' : Matrix (Fin V.rank) (Fin r) D.host.E)
    (B : Matrix (Fin V.rank) (Fin V'.rank) D.host.E) (hs : IsIsoSplit V V' C B) (h1 : adj D C * V.gram * C' = 1)
    (h3 : adj D C' * V.gram * B = 0) (m : Matrix (Fin s) (Fin r) D.host.E) (hm : m.rank = s)
    (X : Mx D s V'.rank) : ∃ n : NI V C, coord V (m * adj D C' * V.gram) B n = X := by
  obtain ⟨m', hm'⟩ := exists_right_inv m hm
  have hr : ∀ {a b : ℕ} (P : Matrix (Fin V.rank) (Fin a) D.host.E) (Q : Matrix (Fin V.rank) (Fin b) D.host.E),
      rat (adj D P * V.gram * Q) = GlobalTheory.MixModel.adj (rat P) ⬝ (gA V ⬝ rat Q) := by
    intro a b P Q
    rw [GlobalTheory.MixModel.rat_mul, GlobalTheory.MixModel.rat_mul, Matrix.mul_assoc]
    rfl
  set c := rat C with hc
  set b := rat B with hb
  set c' := rat C' with hc'
  set G := gA V with hG
  set G' := gA V' with hG'
  have f1 : GlobalTheory.MixModel.adj c ⬝ (G ⬝ c) = 0 := by
    rw [← hr, show adj D C * V.gram * C = 0 from hs.frame.2.2, GlobalTheory.MixModel.rat_zero]
  have f2 : GlobalTheory.MixModel.adj c ⬝ (G ⬝ b) = 0 := by rw [← hr, hs.orth, GlobalTheory.MixModel.rat_zero]
  have f3 : GlobalTheory.MixModel.adj b ⬝ (G ⬝ b) = G' := by rw [← hr, hs.isom]; rfl
  have f6 : GlobalTheory.MixModel.adj c' ⬝ (G ⬝ b) = 0 := by rw [← hr, h3, GlobalTheory.MixModel.rat_zero]
  have f4 : GlobalTheory.MixModel.adj b ⬝ (G ⬝ c) = 0 := by
    have := congrArg GlobalTheory.MixModel.adj f2
    rwa [GlobalTheory.MixModel.adj_mul, GlobalTheory.MixModel.adj_mul, GlobalTheory.MixModel.adj_adj, GlobalTheory.MixModel.adj_gA,
      GlobalTheory.MixModel.adj_zero, Matrix.mul_assoc] at this
  have f5 : GlobalTheory.MixModel.adj c' ⬝ (G ⬝ c) = 1 := by
    have := congrArg GlobalTheory.MixModel.adj (show GlobalTheory.MixModel.adj c ⬝ (G ⬝ c') = 1 by
      rw [← hr, h1, GlobalTheory.MixModel.rat_one])
    rwa [GlobalTheory.MixModel.adj_mul, GlobalTheory.MixModel.adj_mul, GlobalTheory.MixModel.adj_adj, GlobalTheory.MixModel.adj_gA,
      GlobalTheory.MixModel.adj_one, Matrix.mul_assoc] at this
  have e1 : ∀ {q : ℕ} (Y : Matrix (Fin r) (Fin q) (AE D)), GlobalTheory.MixModel.adj c ⬝ (G ⬝ (c ⬝ Y)) = 0 := fun Y => by
    rw [← Matrix.mul_assoc G, ← Matrix.mul_assoc, f1, Matrix.zero_mul]
  have e2 : ∀ {q : ℕ} (Y : Matrix (Fin V'.rank) (Fin q) (AE D)), GlobalTheory.MixModel.adj c ⬝ (G ⬝ (b ⬝ Y)) = 0 := fun Y => by
    rw [← Matrix.mul_assoc G, ← Matrix.mul_assoc, f2, Matrix.zero_mul]
  have e3 : ∀ {q : ℕ} (Y : Matrix (Fin V'.rank) (Fin q) (AE D)), GlobalTheory.MixModel.adj b ⬝ (G ⬝ (b ⬝ Y)) = G' ⬝ Y :=
    fun Y => by rw [← Matrix.mul_assoc G, ← Matrix.mul_assoc, f3]
  have e4 : ∀ {q : ℕ} (Y : Matrix (Fin r) (Fin q) (AE D)), GlobalTheory.MixModel.adj b ⬝ (G ⬝ (c ⬝ Y)) = 0 := fun Y => by
    rw [← Matrix.mul_assoc G, ← Matrix.mul_assoc, f4, Matrix.zero_mul]
  have e5 : ∀ {q : ℕ} (Y : Matrix (Fin r) (Fin q) (AE D)), GlobalTheory.MixModel.adj c' ⬝ (G ⬝ (c ⬝ Y)) = Y := fun Y => by
    rw [← Matrix.mul_assoc G, ← Matrix.mul_assoc, f5, Matrix.one_mul]
  set Z : Matrix (Fin r) (Fin V'.rank) (AE D) := rat m' ⬝ X ⬝ giA V' with hZ
  set u : Matrix (Fin V.rank) (Fin V.rank) (AE D) :=
    c ⬝ (Z ⬝ (GlobalTheory.MixModel.adj b ⬝ G)) - b ⬝ (GlobalTheory.MixModel.adj Z ⬝ (GlobalTheory.MixModel.adj c ⬝ G)) with hu
  set q : Matrix (Fin V.rank) (Fin V.rank) (AE D) :=
    c ⬝ (Z ⬝ (G' ⬝ (GlobalTheory.MixModel.adj Z ⬝ (GlobalTheory.MixModel.adj c ⬝ G)))) with hq
  have ku : GlobalTheory.MixModel.adj u * G = -(G * u) := by
    simp only [hu, GlobalTheory.MixModel.adj_sub, GlobalTheory.MixModel.adj_mul, GlobalTheory.MixModel.adj_adj, hG, GlobalTheory.MixModel.adj_gA,
      Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_assoc, neg_sub]
  have kq : GlobalTheory.MixModel.adj q * G = G * q := by
    simp only [hq, GlobalTheory.MixModel.adj_mul, GlobalTheory.MixModel.adj_adj, hG, hG', GlobalTheory.MixModel.adj_gA, Matrix.mul_assoc]
  have kuu : u * u = -q := by
    simp only [hu, hq, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_assoc, e1, e2, e3, e4, Matrix.mul_zero, sub_zero,
      zero_sub]
  have kuq : u * q = 0 := by
    simp only [hu, hq, Matrix.sub_mul, Matrix.mul_assoc, e1, e4, Matrix.mul_zero, sub_zero]
  have kqu : q * u = 0 := by
    simp only [hu, hq, Matrix.mul_sub, Matrix.mul_assoc, e1, e2, Matrix.mul_zero, sub_zero]
  set N : Matrix (Fin V.rank) (Fin V.rank) (AE D) := 1 + u - half D • q with hN
  have hadjN : GlobalTheory.MixModel.adj N = 1 + GlobalTheory.MixModel.adj u - half D • GlobalTheory.MixModel.adj q := by
    rw [hN, GlobalTheory.MixModel.adj_sub, GlobalTheory.MixModel.adj_add, GlobalTheory.MixModel.adj_one, GlobalTheory.MixModel.adj_smul,
      GlobalTheory.MixModel.cA_half]
  have hunit : GlobalTheory.MixModel.adj N * (gA V * N) = gA V := by
    rw [hadjN, ← Matrix.mul_assoc]
    exact unit_aux (half D) GlobalTheory.MixModel.half_add_half G u q _ _ ku kq kuu kuq kqu
  set n : GA D V := ofMat V N hunit with hn
  have hN1 : mt V n - 1 = u - half D • q := by
    rw [hn, GlobalTheory.MixModel.mt_ofMat, hN]; abel
  have kuc : u ⬝ c = 0 := by
    simp only [hu, Matrix.sub_mul, Matrix.mul_assoc, f1, f4, Matrix.mul_zero, sub_zero]
  have kqc : q ⬝ c = 0 := by
    simp only [hq, Matrix.mul_assoc, f1, Matrix.mul_zero]
  have kcu : (GlobalTheory.MixModel.adj c ⬝ G) ⬝ u = 0 := by
    simp only [hu, Matrix.mul_sub, Matrix.mul_assoc, e1, e2, sub_zero]
  have kcq : (GlobalTheory.MixModel.adj c ⬝ G) ⬝ q = 0 := by
    simp only [hq, Matrix.mul_assoc, e1]
  have kub : u ⬝ b = c ⬝ (Z ⬝ G') := by
    simp only [hu, Matrix.sub_mul, Matrix.mul_assoc, f2, f3, Matrix.mul_zero, sub_zero]
  have kqb : q ⬝ b = 0 := by
    simp only [hq, Matrix.mul_assoc, f2, Matrix.mul_zero]
  have he : (Formalism.UG.cT (D.sp.cm.sig : D.host.E →+* D.host.E) C * V.gram).map (incA D) =
      GlobalTheory.MixModel.adj c ⬝ G := GlobalTheory.MixModel.rat_mul _ _
  have hmem : n ∈ NI V C := by
    refine Subgroup.subset_closure ⟨?_, ?_, ?_⟩
    · change (mt V n - 1) ⬝ c = 0
      rw [hN1, Matrix.sub_mul, kuc, Matrix.smul_mul, kqc, smul_zero, sub_zero]
    · rw [he]
      change (GlobalTheory.MixModel.adj c ⬝ G) ⬝ (mt V n - 1) = 0
      rw [hN1, Matrix.mul_sub, kcu, Matrix.mul_smul, kcq, smul_zero, sub_zero]
    · intro x hx
      set xA : Fin V.rank → AE D := fun i => incA D (x i) with hxA
      have hz : GlobalTheory.MixModel.adj c *ᵥ (G *ᵥ xA) = 0 := by
        rw [Matrix.mulVec_mulVec, ← he]
        funext i
        have := congrArg (incA D) (congrFun hx i)
        rw [RingHom.map_mulVec, Pi.zero_apply, map_zero] at this
        exact this
      refine ⟨(Z ⬝ (GlobalTheory.MixModel.adj b ⬝ G)) *ᵥ xA, ?_⟩
      change (mt V n - 1) *ᵥ xA = _
      rw [hN1, Matrix.sub_mulVec, Matrix.smul_mulVec]
      have hu' : u *ᵥ xA = c *ᵥ ((Z ⬝ (GlobalTheory.MixModel.adj b ⬝ G)) *ᵥ xA) := by
        rw [hu, Matrix.sub_mulVec, ← Matrix.mulVec_mulVec (M := b), ← Matrix.mulVec_mulVec (M := GlobalTheory.MixModel.adj Z),
          ← Matrix.mulVec_mulVec (M := GlobalTheory.MixModel.adj c), hz, Matrix.mulVec_zero, Matrix.mulVec_zero, sub_zero,
          Matrix.mulVec_mulVec]
      have hq' : q *ᵥ xA = 0 := by
        rw [hq, ← Matrix.mulVec_mulVec (M := c), ← Matrix.mulVec_mulVec (M := Z), ← Matrix.mulVec_mulVec (M := G'),
          ← Matrix.mulVec_mulVec (M := GlobalTheory.MixModel.adj Z), ← Matrix.mulVec_mulVec (M := GlobalTheory.MixModel.adj c), hz,
          Matrix.mulVec_zero, Matrix.mulVec_zero, Matrix.mulVec_zero, Matrix.mulVec_zero]
      rw [hu', hq', smul_zero, sub_zero]
      rfl
  refine ⟨⟨n, hmem⟩, ?_⟩
  have hM : (m * adj D C' * V.gram).map (incA D) = rat m ⬝ (GlobalTheory.MixModel.adj c' ⬝ G) := by
    change rat (m * adj D C' * V.gram) = _
    rw [GlobalTheory.MixModel.rat_mul, GlobalTheory.MixModel.rat_mul, Matrix.mul_assoc]
    rfl
  change (m * adj D C' * V.gram).map (incA D) ⬝ (mt V n - 1) ⬝ b = X
  rw [hM, hN1, Matrix.mul_assoc, Matrix.sub_mul, kub, Matrix.smul_mul, kqb, smul_zero, sub_zero, Matrix.mul_assoc,
    Matrix.mul_assoc, e5, hZ, Matrix.mul_assoc, Matrix.mul_assoc, hG', GlobalTheory.MixModel.giA_mul_gA, Matrix.mul_one,
    ← Matrix.mul_assoc, ← GlobalTheory.MixModel.rat_mul, hm', GlobalTheory.MixModel.rat_one, Matrix.one_mul]
