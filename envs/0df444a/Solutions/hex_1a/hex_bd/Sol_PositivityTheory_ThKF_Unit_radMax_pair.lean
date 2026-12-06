-- Prove2me | solution 1 for PositivityTheory.ThKF.Unit.radMax_pair
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T21:28:26.804234+00:00
-- url     : https://prove2.me/submissions/134c1aed-f10d-4388-bf56-728e8e244530

import Definitions.hex_e2.hex_1d.Def_Development_WeilBound_ThetaLifts_CartanFactorisation_ExistsGreatestProperInvariantSubmoduleOfSide
import Definitions.hex_d8.hex_4c.Def_Development_WeilBound_ThetaLifts_CartanFactorisation_TensMax
import Definitions.hex_9d.hex_73.Def_Development_WeilBound_ThetaLifts_CartanFactorisation_UnitDef
import Definitions.hex_f7.hex_7a.Def_Development_WeilBound_ThetaLifts_CartanFactorisation_PolCount
import Definitions.hex_2a.hex_3c.Def_Development_WeilBound_ThetaLifts_ConeHypotheses_PureEqPureA
import Definitions.hex_00.hex_82.Def_Development_WeilBound_CoreStatements_GaussianSeminormBounds_RealSeminormFiltration_RLLines
import Definitions.hex_1c.hex_07.Def_Development_WeilBound_CoreStatements_GaussianSeminormBounds_RealSeminormFiltration_RLParity
import Definitions.hex_3c.hex_16.Def_Development_WeilBound_ThetaLifts_CartanFactorisation_FockSecondActionMatrixUnitEq
import Theorems.hex_17.hex_13.Thm_PositivityTheory_ThKF_Unit_atL_tprod
import Theorems.hex_b8.hex_d5.Thm_PositivityTheory_ThKF_Unit_decomp
import Theorems.hex_14.hex_18.Thm_PositivityTheory_ThKF_Unit_fockFirstAction_matrixUnit_eq
import Theorems.hex_6c.hex_95.Thm_PositivityTheory_ThKF_Unit_fockSecondAction_matrixUnit_eq
import Theorems.hex_be.hex_25.Thm_PositivityTheory_ThKF_Unit_line_at
import Theorems.hex_83.hex_f4.Thm_PositivityTheory_ThKF_Unit_star_E
import Theorems.hex_bb.hex_6d.Thm_PositivityTheory_ThKF_Unit_tens_max
import Theorems.hex_8e.hex_c7.Thm_PositivityTheory_ThKF_Unit_tr_upq

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.ThKF PositivityTheory.ThKF.Unit
open scoped TensorProduct Matrix Classical
open NumberField Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.BasicNotions.TH GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.RealLift GlobalTheory.ThK PiTensorProduct
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
theorem solution {n d P Q R S : ℕ} {X : Spc F E n} {W : Spc F E d} {B : Base F E} {M : Model σ X W} {om : Rep σ X W}
    (hcm : IsCMExt F E σ) {A : InfinitePlace F → Matrix (Fin n) (Ix P Q) ℂ} {C : InfinitePlace F → Matrix (Fin d) (Ix R S) ℂ}
    (fr : Framed B.emb (incM F X.J) (incM F W.J) 1 Complex.I A C) {Φ : Tens F P Q R S →ₗ[ℂ] SInf F (Fin n × Fin d)}
    (inj : Function.Injective Φ) (hr : LinearMap.range Φ = M.Pol B.ψ B.emb) {c₁ c₂ : InfinitePlace F → ℂ}
    (h1 : ActsBy B.emb A (om.comp (MonoidHom.inl _ _)) Φ (fockAct1 P Q R S) c₁)
    (h2 : ActsBy B.emb C (om.comp (MonoidHom.inr _ _)) Φ (fockAct2 P Q R S) c₂) (hc₂ : ∀ w, starRingEnd ℂ (c₂ w) = c₂ w)
    (ho : ∀ w, One P Q R S (-c₁ w)) : RadMaxAt B M om := by
  intro β hs hX hW N hN hNs
  let φ : Tens F P Q R S →ₗ[ℂ] M.Pol B.ψ B.emb := Φ.codRestrict _ fun T => hr ▸ LinearMap.mem_range_self Φ T
  have sj : Function.Surjective φ := fun y => by
    obtain ⟨T, hT⟩ : y.1 ∈ LinearMap.range Φ := by rw [hr]; exact y.2
    exact ⟨T, Subtype.ext hT⟩
  let β' : Tens F P Q R S →ₗ⋆[ℂ] Tens F P Q R S →ₗ[ℂ] ℂ := (β.compl₂ φ).comp φ
  have hβ' : ∀ x y, β' x y = β (φ x) (φ y) := fun _ _ => rfl
  have sA : ∀ w Z T y, β' (atL w (fockAct1 P Q R S Z) T + (c₁ w * Z.trace) • T) y = 0 := fun w Z T y => by
    have u : ∀ Z ∈ upq P Q, β' (atL w (fockAct1 P Q R S Z) T + (c₁ w * Z.trace) • T) y = 0 := fun Z hZ => by
      obtain ⟨γ, hγ, h⟩ := line_at hcm fr.2.1 h1 w hZ
      rw [hβ', hX γ hγ (φ T) (φ _) (h T)]; rfl
    obtain ⟨Z₁, a1, Z₂, a2, rfl, -⟩ := decomp Z
    have e : atL w (fockAct1 P Q R S (Z₁ + Complex.I • Z₂)) T + (c₁ w * (Z₁ + Complex.I • Z₂).trace) • T =
        (atL w (fockAct1 P Q R S Z₁) T + (c₁ w * Z₁.trace) • T) +
          Complex.I • (atL w (fockAct1 P Q R S Z₂) T + (c₁ w * Z₂.trace) • T) := by
      simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, Matrix.trace_add, Matrix.trace_smul, smul_eq_mul]
      module
    rw [e, map_add, LinearMap.map_smulₛₗ, LinearMap.add_apply, LinearMap.smul_apply, u Z₁ a1, u Z₂ a2, smul_zero, add_zero]
  have sB : ∀ w (Z : Mat R S) x y, β' (atL w (fockAct2 P Q R S Z) x) y =
      β' x (atL w (fockAct2 P Q R S (Jm R S * Zᴴ * Jm R S)) y) := fun w Z x y => by
    have u : ∀ Z ∈ upq R S, β' (atL w (fockAct2 P Q R S Z) x) y = -β' x (atL w (fockAct2 P Q R S Z) y) := fun Z hZ => by
      obtain ⟨γ, hγ, h⟩ := line_at hcm fr.2.2 h2 w hZ
      have := hW γ hγ (φ x) (φ _) (φ y) (φ _) (h x) (h y)
      rw [← hβ', ← hβ'] at this
      simp only [map_add, LinearMap.add_apply, LinearMap.map_smulₛₗ, LinearMap.smul_apply, map_mul, hc₂, tr_upq hZ,
        smul_eq_mul, RingHom.id_apply] at this
      linear_combination this
    obtain ⟨Z₁, a1, Z₂, a2, e1, e2⟩ := decomp Z
    rw [e2, e1]
    simp only [map_add, map_neg, map_smul, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.neg_apply, LinearMap.map_smulₛₗ,
      u Z₁ a1, u Z₂ a2, Complex.conj_I, smul_eq_mul, RingHom.id_apply]
    ring
  choose K k1 k2 k3 k4 using ho
  have key := tens_max (V := fun _ : InfinitePlace F => Formalism.BasicNotions.TH.Pol P Q R S) (A := fun _ => Mat R S)
    (fun _ Z => fockAct2 P Q R S Z) K
    (fun _ => by rw [← (MvPolynomial.basisMonomials _ ℂ).mk_eq_rank'']; exact Cardinal.mk_le_aleph0) k1
    (fun w Z x hx => fockSecondAction_matrixUnit_eq P Q R S ▸ k2 w Z x hx) (fun w N h h' => k3 w N h (fockSecondAction_matrixUnit_eq P Q R S ▸ h'))
    (LinearMap.ker β') (fun f w hf => by
      refine LinearMap.mem_ker.2 (PiTensorProduct.ext (MultilinearMap.ext fun t => ?_))
      let j : (InfinitePlace F → Formalism.BasicNotions.TH.Pol P Q R S) → Formalism.BasicNotions.TH.Pol P Q R S →ₗ[ℂ] Tens F P Q R S := fun t =>
        (PiTensorProduct.tprod ℂ).toLinearMap t w
      have hj : ∀ t (L : Module.End ℂ (Formalism.BasicNotions.TH.Pol P Q R S)) x, j t (L x) = atL w L (j t x) := fun t L x => (atL_tprod w L t x).symm
      have b1 : ∀ t Z x, j t (fockAct1 P Q R S Z x - (-c₁ w * Z.trace) • x) =
          atL w (fockAct1 P Q R S Z) (j t x) + (c₁ w * Z.trace) • j t x := fun t Z x => by
        rw [map_sub, map_smul, hj t, neg_mul, neg_smul, sub_neg_eq_add]
      have := k4 w ((β'.compl₂ (j t)).comp (j f))
        (fun Z x y => by rw [fockFirstAction_matrixUnit_eq]; exact (congrArg (fun z => β' z (j t y)) (b1 f Z x)).trans (sA w Z _ _))
        (fun Z x y => by
          rw [fockFirstAction_matrixUnit_eq]
          show β' (j f y) (j t _) = 0
          rw [b1, hβ', hs, ← hβ', sA, map_zero])
        (fun a b x y => by
          rw [fockSecondAction_matrixUnit_eq]
          show β' (j f _) (j t y) = _ * β' (j f x) (j t _)
          rw [hj f, hj t, sB, star_E, map_smul, map_smul, LinearMap.smul_apply, map_smul, smul_eq_mul])
        (f w) hf
      have h3 : β' (j f (f w)) (j t (t w)) = 0 := LinearMap.congr_fun this (t w)
      simpa [j] using h3)
    (N.comap φ) (fun x hx => hN (LinearMap.ext fun y => by
      obtain ⟨y, rfl⟩ := sj y
      exact LinearMap.congr_fun hx y))
    (fun w Z x hx => by
      have u : ∀ Z ∈ upq R S, atL w (fockAct2 P Q R S Z) x ∈ N.comap φ := fun Z hZ => by
        obtain ⟨γ, hγ, h⟩ := line_at hcm fr.2.2 h2 w hZ
        have : _ ∈ N.comap φ := hNs γ hγ (φ x) hx (φ _) (h x)
        simpa using (N.comap φ).sub_mem this ((N.comap φ).smul_mem (c₂ w * Z.trace) hx)
      obtain ⟨Z₁, a1, Z₂, a2, rfl, -⟩ := decomp Z
      show atL w (fockAct2 P Q R S _) x ∈ _
      simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply]
      exact add_mem (u Z₁ a1) (Submodule.smul_mem _ _ (u Z₂ a2)))
  rcases key with e | e
  · refine Or.inl fun x hx => ?_
    obtain ⟨x, rfl⟩ := sj x
    refine LinearMap.ext fun y => ?_
    obtain ⟨y, rfl⟩ := sj y
    exact LinearMap.congr_fun (e hx) y
  · refine Or.inr (eq_top_iff.2 fun x _ => ?_)
    obtain ⟨x, rfl⟩ := sj x
    exact (e ▸ Submodule.mem_top : x ∈ N.comap φ)
