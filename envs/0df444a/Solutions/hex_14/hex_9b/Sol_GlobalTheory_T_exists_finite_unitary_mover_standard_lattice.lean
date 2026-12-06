-- Prove2me | solution 1 for GlobalTheory.T.exists_finite_unitary_mover_standard_lattice
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T17:18:37.371789+00:00
-- url     : https://prove2.me/submissions/bc09e391-005f-46a2-b083-89d455c5408f

import Mathlib
import Definitions.hex_49.hex_67.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsFiniteUnitaryMoverStandardLattice
import Definitions.hex_5c.hex_da.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_RedMFrMapAdjZero
import Definitions.hex_b5.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsFiniteUnitaryMoverStandardLatticeStatement
import Theorems.hex_a2.hex_9c.Thm_GlobalTheory_DualPairCheck_cA_cA
import Theorems.hex_cc.hex_45.Thm_GlobalTheory_MoverGlue_exists_mov
import Theorems.hex_55.hex_62.Thm_GlobalTheory_MoverGlue_glue_unitary
import Theorems.hex_74.hex_a2.Thm_GlobalTheory_MoverGlue_map_smul_ringHom
import Theorems.hex_39.hex_50.Thm_GlobalTheory_MoverGlue_off_smul_glue_cT
import Theorems.hex_76.hex_1e.Thm_GlobalTheory_MoverGlue_smul_glue
import Theorems.hex_01.hex_89.Thm_GlobalTheory_PlaceVec_idemSum_mul_self
import Theorems.hex_d3.hex_19.Thm_GlobalTheory_SplitScalar_adele_ext
import Theorems.hex_93.hex_94.Thm_GlobalTheory_UnitaryGlue_adelic_glue
import Theorems.hex_7b.hex_d7.Thm_GlobalTheory_UnitaryGlue_map_sigR
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false
set_option maxHeartbeats 1000000

section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.FWT Formalism.L2.Pj
open MeasureTheory IsDedekindDomain NumberField Matrix Complex
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.FD GlobalTheory GlobalTheory.ThFr GlobalTheory.Ker GlobalTheory.AdSpan
open GlobalTheory.SW hiding Level
open scoped TensorProduct ComplexConjugate Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 400000
open GlobalTheory.MoverGlue
theorem GlobalTheory.LiftLevel.exists_mover : ∀ (D : D7) (S T : HSp D) (C : Ctx S T) (hn : T.rank ≤ S.rank) (ΛT : Lt D.host.E T.rank), IsSelfDualC T ΛT → IsAA C.X.Λ ΛT → ∀ (βS : GL (Fin S.rank) (Lev.EAf D)) (βT : GL (Fin T.rank) (Lev.EAf D)), Formalism.L2.DIV.IsFrame βS (stdL D.host.E S.rank) → Formalism.L2.DIV.IsFrame βT ΛT → ∀ (Pg Q : Finset (Formalism.L2.DIV.Pl D.host.E)) (ξ : ∀ PP : Formalism.L2.DIV.Pl D.host.E, (Formalism.L2.DIV.kP PP)ˣ →* ℂˣ), Pg.Nonempty → (∀ PP, PP ∈ Pg ∨ PP ∈ Q → (2 : 𝓞 D.host.E) ∉ PP.asIdeal) → ∀ e : AE D, IsIdemSum e (Pg ∪ Q) → ∀ a : AE D, (∃ b : AE D, a * b = e) → ∃ (k₀ : GA D S) (Λ' : Lt D.host.E S.rank), GlobalTheory.LiftLevel.IsMover S T βS βT e a k₀ ∧ IsMov (fmtC S k₀⁻¹) Λ' (stdL D.host.E S.rank) := by
  intro D S T C hn ΛT hSD hAA βS βT hβS hβT Pg Q ξ hPg h2 e he a hab
  obtain ⟨b, hab⟩ := hab
  have he2 : e * e = e := GlobalTheory.PlaceVec.idemSum_mul_self he
  have hec : e * cA D e = 0 := he.2
  let φ : (Af D.host.F ⊗[D.host.F] D.host.E) →+* EAf D :=
    (Algebra.TensorProduct.comm D.host.F (Af D.host.F) D.host.E).toAlgHom.toRingHom
  let ψ : EAf D →+* (Af D.host.F ⊗[D.host.F] D.host.E) :=
    (Algebra.TensorProduct.comm D.host.F (Af D.host.F) D.host.E).symm.toAlgHom.toRingHom
  have hφψ : ∀ z, φ (ψ z) = z := fun z => AlgEquiv.apply_symm_apply _ z
  have htoE : ∀ z : AE D, toEAf D z = φ (finPart D z) := fun z => rfl
  let σ : (Af D.host.F ⊗[D.host.F] D.host.E) →+* (Af D.host.F ⊗[D.host.F] D.host.E) :=
    sigR (Af D.host.F) D.sp.cm.sig
  have hσ : ∀ z, σ (σ z) = z := by
    intro z
    induction z using TensorProduct.induction_on with
    | zero => simp
    | tmul x y =>
      show (Algebra.TensorProduct.map (AlgHom.id _ _) D.sp.cm.sig) ((Algebra.TensorProduct.map (AlgHom.id _ _) D.sp.cm.sig) (x ⊗ₜ y)) = x ⊗ₜ y
      simp only [Algebra.TensorProduct.map_tmul, AlgHom.id_apply]
      congr 1
      exact star_star y
    | add x y hx hy => rw [map_add, map_add, hx, hy]
  have hfc : ∀ z : AE D, finPart D (cA D z) = σ (finPart D z) := fun z =>
    GlobalTheory.UnitaryGlue.map_sigR (sndA D.host.F) D.sp.cm.sig z
  set ε := finPart D e with hεdef
  have hεε : ε * ε = ε := by rw [← map_mul, he2]
  have hεσ : ε * σ ε = 0 := by rw [← hfc, ← map_mul, hec, map_zero]
  let Bs : Matrix (Fin S.rank) (Fin S.rank) (Af D.host.F ⊗[D.host.F] D.host.E) := βS.val.map ψ
  let Bi : Matrix (Fin S.rank) (Fin S.rank) (Af D.host.F ⊗[D.host.F] D.host.E) :=
    (βS⁻¹).val.map ψ
  have hBB : Bs * Bi = 1 := by
    rw [← Matrix.map_mul, Units.mul_inv, Matrix.map_one _ (map_zero _) (map_one _)]
  have hBB' : Bi * Bs = 1 := by
    rw [← Matrix.map_mul, Units.inv_mul, Matrix.map_one _ (map_zero _) (map_one _)]
  let P := finPart D a • Bs
  let Qm := finPart D b • Bi
  have hPQ : ε • (P * Qm) = ε • (1 : Matrix (Fin S.rank) (Fin S.rank) _) := by
    rw [smul_mul_smul_comm, hBB, smul_smul, ← map_mul, ← map_mul, hab, he2]
  have hQP : ε • (Qm * P) = ε • (1 : Matrix (Fin S.rank) (Fin S.rank) _) := by
    rw [smul_mul_smul_comm, hBB', smul_smul, ← map_mul, ← map_mul, mul_comm b a, hab, he2]
  obtain ⟨hu1, hu2⟩ := glue_unitary σ hσ ε hεε hεσ P Qm hPQ hQP
  set hf := glue σ ε P Qm with hhf
  let gfGL : GL (Fin S.rank) (Af D.host.F ⊗[D.host.F] D.host.E) := ⟨hf, (hf.map σ)ᵀ, hu1, hu2⟩
  have hJ : JR (F := D.host.F) (Af D.host.F) (HSpace.gram S) = 1 := by
    rw [C.m.gS]; exact Matrix.map_one _ (map_zero _) (map_one _)
  have hmem : gfGL ∈ HR (Af D.host.F) D.sp.cm.sig (HSpace.gram S) := by
    show Formalism.UG.cT σ hf * JR (F := D.host.F) (Af D.host.F) (HSpace.gram S) * hf = JR (F := D.host.F) (Af D.host.F) (HSpace.gram S)
    rw [hJ, Matrix.mul_one]; exact hu2
  obtain ⟨g, hgC, hgf⟩ := (GlobalTheory.UnitaryGlue.adelic_glue D S).1 gfGL hmem
  obtain ⟨Λ', hΛ'⟩ := exists_mov S g

  have hmt1 : Formalism.L2.Theta.mt T (1 : GA D T) = 1 := by
    simp only [Formalism.L2.Theta.mt, map_one, Units.val_one]
  have hact : ∀ x : WO S T, actO S T g 1 x = HMul.hMul (x : Matrix (Fin T.rank) (Fin S.rank) (AE D)) (Formalism.L2.Theta.mt S g⁻¹) := by
    intro x; show HMul.hMul (HMul.hMul (Formalism.L2.Theta.mt T 1) (x : Matrix (Fin T.rank) (Fin S.rank) (AE D))) (Formalism.L2.Theta.mt S g⁻¹) = _; rw [hmt1, Matrix.one_mul]
  have hKf : (Formalism.L2.Theta.mt S g⁻¹).map (finPart D) = (hf.map σ)ᵀ := by
    have h1 : ((finHom S g⁻¹).val) = (Formalism.L2.Theta.mt S g⁻¹).map (finPart D) := rfl
    rw [← h1, map_inv, hgf]; rfl
  have hKi : (Formalism.L2.Theta.mt S g⁻¹).map (infPart D) = 1 := by
    have h1 : ((infHom S g⁻¹).val) = (Formalism.L2.Theta.mt S g⁻¹).map (infPart D) := rfl
    have hg1 : infHom S g = 1 := hgC
    rw [← h1, map_inv, hg1, inv_one, Units.val_one]
  refine ⟨g, Λ', ⟨hgC, ?_, ?_⟩, hΛ'⟩
  · intro x hx
    rw [hact]
    have hX : (1 - ε - σ ε) • x.map (finPart D) = x.map (finPart D) := by
      ext i j
      have := congrArg (finPart D) (hx i j)
      rw [map_mul, map_sub, map_sub, map_one, hfc] at this
      simpa only [Matrix.smul_apply, Matrix.map_apply, smul_eq_mul] using this
    ext i j
    refine GlobalTheory.SplitScalar.adele_ext ?_ ?_
    · have h := congrFun (congrFun (show (HMul.hMul (x : Matrix (Fin T.rank) (Fin S.rank) (AE D)) (Formalism.L2.Theta.mt S g⁻¹)).map (infPart D) = x.map (infPart D) by
        rw [Matrix.map_mul, hKi, Matrix.mul_one]) i) j
      simpa only [Matrix.map_apply] using h
    · have h := congrFun (congrFun (show (HMul.hMul (x : Matrix (Fin T.rank) (Fin S.rank) (AE D)) (Formalism.L2.Theta.mt S g⁻¹)).map (finPart D) = x.map (finPart D) by
        rw [Matrix.map_mul, hKf]
        conv_lhs => rw [← hX]
        rw [Matrix.smul_mul, ← Matrix.mul_smul, off_smul_glue_cT σ hσ ε hεε hεσ, Matrix.mul_smul, Matrix.mul_one, hX]) i) j
      simpa only [Matrix.map_apply] using h
  · intro x hx
    rw [hact]
    have hcK : ((Formalism.L2.Theta.mt S g⁻¹).map (cA D))ᵀ.map (toEAf D) = hf.map φ := by
      ext i j
      have hk := congrFun (congrFun hKf j) i
      simp only [Matrix.map_apply, Matrix.transpose_apply] at hk ⊢
      rw [htoE, hfc, hk, hσ]
    have hεhf : (toEAf D e) • hf.map φ = (toEAf D e * toEAf D a) • βS.val := by
      have h1 : ε • hf = ε • P := smul_glue σ ε hεε hεσ P Qm
      ext i j
      have h2 := congrFun (congrFun h1 i) j
      simp only [Matrix.smul_apply, smul_eq_mul, Matrix.map_apply] at h2 ⊢
      rw [htoE, htoE, ← map_mul, h2]
      simp only [P, Bs, Matrix.smul_apply, Matrix.map_apply, smul_eq_mul, map_mul, hφψ, hεdef, mul_assoc]
    set Z := (HMul.hMul ((x.map (cA D))ᵀ : Matrix (Fin S.rank) (Fin T.rank) (AE D)) ((HSpace.gram T).map (incA D))).map (toEAf D) with hZdef
    have hxc : e • (x.map (cA D))ᵀ = (x.map (cA D))ᵀ := by
      ext i j
      have := congrArg (cA D) (hx j i)
      rw [map_mul, GlobalTheory.DualPairCheck.cA_cA] at this
      simpa only [Matrix.smul_apply, Matrix.transpose_apply, Matrix.map_apply, smul_eq_mul] using this
    have hZ : toEAf D e • Z = Z := by
      rw [hZdef]
      conv_rhs => rw [← hxc]
      rw [Matrix.smul_mul, GlobalTheory.MoverGlue.map_smul_ringHom]
    have hL2 : (HMul.hMul (((HMul.hMul (x : Matrix (Fin T.rank) (Fin S.rank) (AE D)) (Formalism.L2.Theta.mt S g⁻¹)).map (cA D))ᵀ : Matrix (Fin S.rank) (Fin T.rank) (AE D)) ((HSpace.gram T).map (incA D))).map (toEAf D) =
        HMul.hMul (hf.map φ) Z := by
      have h3 : (((HMul.hMul (x : Matrix (Fin T.rank) (Fin S.rank) (AE D)) (Formalism.L2.Theta.mt S g⁻¹)).map (cA D))ᵀ :
          Matrix (Fin S.rank) (Fin T.rank) (AE D)) = HMul.hMul ((Formalism.L2.Theta.mt S g⁻¹).map (cA D))ᵀ
          ((x.map (cA D))ᵀ : Matrix (Fin S.rank) (Fin T.rank) (AE D)) := by
        rw [Matrix.map_mul, Matrix.transpose_mul]
      rw [h3, Matrix.mul_assoc, Matrix.map_mul, hcK]
    have hLHS : HMul.hMul (HMul.hMul (βS⁻¹).val (HMul.hMul (hf.map φ) Z)) βT.val = (toEAf D e * toEAf D a) • HMul.hMul Z βT.val := by
      conv_lhs => rw [← hZ]
      rw [Matrix.mul_smul, ← Matrix.smul_mul, hεhf, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul,
        ← Matrix.mul_assoc, Units.inv_mul, Matrix.one_mul]
    have hRHS : toEAf D a • HMul.hMul βS.val (HMul.hMul (HMul.hMul (βS⁻¹).val Z) βT.val) = (toEAf D e * toEAf D a) • HMul.hMul Z βT.val := by
      rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, Units.mul_inv, Matrix.one_mul]
      conv_lhs => rw [← hZ]
      rw [Matrix.smul_mul, smul_smul, mul_comm (toEAf D a)]
    unfold GlobalTheory.LiftLevel.adjA frMapAdj
    have hGS : (HSpace.gram S)⁻¹.map (incA D) = 1 := by
      rw [C.m.gS]; simp
    rw [hGS]
    simp only [Matrix.one_mul]
    rw [hL2, hLHS, ← hRHS]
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
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.FWT Formalism.L2.Pj
open MeasureTheory IsDedekindDomain NumberField Matrix Complex
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.FD GlobalTheory GlobalTheory.ThFr GlobalTheory.Ker GlobalTheory.AdSpan
open GlobalTheory.SW hiding Level
open scoped TensorProduct ComplexConjugate Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar
set_option maxHeartbeats 1000000
theorem solution : ∀ (D : D7) (S T : HSp D) (C : Ctx S T) (hn : T.rank ≤ S.rank) (ΛT : Lt D.host.E T.rank), IsSelfDualC T ΛT → IsAA C.X.Λ ΛT → ∀ (βS : GL (Fin S.rank) (Lev.EAf D)) (βT : GL (Fin T.rank) (Lev.EAf D)), Formalism.L2.DIV.IsFrame βS (stdL D.host.E S.rank) → Formalism.L2.DIV.IsFrame βT ΛT → ∀ (Pg Q : Finset (Formalism.L2.DIV.Pl D.host.E)) (ξ : ∀ PP : Formalism.L2.DIV.Pl D.host.E, (Formalism.L2.DIV.kP PP)ˣ →* ℂˣ), Pg.Nonempty → (∀ PP, PP ∈ Pg ∨ PP ∈ Q → (2 : 𝓞 D.host.E) ∉ PP.asIdeal) → ∀ e : AE D, IsIdemSum e (Pg ∪ Q) → ∀ a : AE D, (∃ b : AE D, a * b = e) → ∃ (k₀ : GA D S) (Λ' : Lt D.host.E S.rank), GlobalTheory.LiftLevel.IsMover S T βS βT e a k₀ ∧ IsMov (fmtC S k₀⁻¹) Λ' (stdL D.host.E S.rank) := by
  first | exact @GlobalTheory.LiftLevel.exists_mover | exact GlobalTheory.LiftLevel.exists_mover | (intros; apply GlobalTheory.LiftLevel.exists_mover <;> assumption)
