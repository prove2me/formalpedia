-- Prove2me | solution 2 for GlobalTheory.WeilVacMove.isLineAt_lineAt
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-11-30T06:55:14.21717+00:00
-- url     : https://prove2.me/submissions/fa98f69c-d006-467c-bf4e-77ed61bc98ab

import Mathlib
import Definitions.hex_49.hex_83.Def_Formalism_LocalToGlobal_IndefiniteReal_DatumVec
import Definitions.hex_2a.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ExistsInverseChart
import Definitions.hex_4a.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_SymplecticRealPartVanish
import Definitions.hex_dd.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_SmoothIffRealCoordinatesAndRealLines
import Definitions.hex_1b.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_ContinuousOfHeisenbergLevelAndSmooth
import Definitions.hex_c8.hex_76.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_HasDerivAtZeroAndIsTheta
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField Matrix
open scoped TensorProduct ContDiff Topology
open GlobalTheory GlobalTheory.WeilVacMove
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.FockCompare
variable {D : D7}
variable {ψ : AddChar (AF D.host.F) ℂ} {S T : HSp D}
variable {θ : InfFam D} {σ : (D.what₂.Tau → ℂ) →+ AE D}
theorem star_sqd_aux (D : D7) : star D.host.sqrtMinusD = -D.host.sqrtMinusD := by
  haveI : IsCMField D.host.E := D.host.isCMField_hostE
  apply D.host.φ₀.injective
  have h := D.host.φ₀_mem
  simp only [Formalism.HC.HostRaw.cmType, Set.mem_setOf_eq] at h
  rw [map_neg]
  show D.host.φ₀ (IsCMField.complexConj D.host.E D.host.sqrtMinusD) = -(D.host.φ₀ D.host.sqrtMinusD)
  rw [IsCMField.complexEmbedding_complexConj]
  have h' : D.host.φ₀ D.host.sqrtMinusD = Complex.I * (Real.sqrt D.host.d : ℂ) := h
  rw [h']
  simp [Complex.conj_ofReal]


noncomputable def rho_aux (D : D7) : ℝ →+* Ainf D.host.F :=
  Pi.ringHom fun w : InfinitePlace D.host.F =>
    (InfinitePlace.Completion.ringEquivRealOfIsReal (IsTotallyReal.isReal w)).symm.toRingHom

theorem rho_cont_aux (D : D7) : Continuous (rho_aux D) := by
  refine continuous_pi fun w => ?_
  have hv := IsTotallyReal.isReal w
  have hiso := (InfinitePlace.Completion.isometry_extensionEmbeddingOfIsReal hv).right_inv
    (g := (InfinitePlace.Completion.ringEquivRealOfIsReal hv).symm)
    (fun r => (InfinitePlace.Completion.ringEquivRealOfIsReal hv).apply_symm_apply r)
  exact hiso.continuous

theorem theta_rho_aux (D : D7) (θ : InfFam D) (hθ : IsInfFam θ) (τ : D.what₂.Tau) (r : ℝ) :
    θ τ (rho_aux D r ⊗ₜ[D.host.F] (1 : D.host.E)) = (r : ℂ) := by
  let f : ℝ →+* ℂ := ((θ τ).comp Algebra.TensorProduct.includeLeftRingHom).comp (rho_aux D)
  have hf : Continuous f := (hθ τ).2.comp (rho_cont_aux D)
  have := Rat.denseRange_cast.equalizer hf Complex.continuous_ofReal (funext fun q : ℚ => by
    simp only [Function.comp, map_ratCast, Complex.ofReal_ratCast])
  exact congrFun this r

theorem sqd_ne_aux (D : D7) : D.host.sqd ≠ 0 := by
  intro h0
  have := D.host.sqd_sq
  rw [h0] at this
  have hd : (D.host.d : D.host.E) ≠ 0 := by exact_mod_cast D.host.hyp.2.1.ne_zero
  apply hd; linear_combination this

theorem sign_cc_aux (D : D7) [IsCMField D.host.E] :
    (D.host.gal ((IsCMField.complexConj D.host.E).restrictScalars ℚ)).1.2 = -1 := by
  have h1 := D.host.gal_sqd ((IsCMField.complexConj D.host.E).restrictScalars ℚ)
  have h2 : ((IsCMField.complexConj D.host.E).restrictScalars ℚ) D.host.sqd = -D.host.sqd := star_sqd_aux D
  rw [h2] at h1
  have hs := sqd_ne_aux D
  have h3 : ((((D.host.gal ((IsCMField.complexConj D.host.E).restrictScalars ℚ)).1.2 : ℤˣ) : ℤ)) = -1 := by
    have : (((((D.host.gal ((IsCMField.complexConj D.host.E).restrictScalars ℚ)).1.2 : ℤˣ) : ℤ) : D.host.E) + 1) *
        D.host.sqd = 0 := by linear_combination -h1
    have h4 := (mul_eq_zero.1 this).resolve_right hs
    exact_mod_cast (eq_neg_of_add_eq_zero_left h4)
  exact Units.ext h3

theorem gal_two_aux (D : D7) [IsCMField D.host.E] (σ : D.host.E ≃ₐ[D.host.F] D.host.E) :
    σ = 1 ∨ σ = IsCMField.complexConj D.host.E := by
  classical
  have hne : IsCMField.complexConj D.host.E ≠ 1 := IsCMField.complexConj_ne_one D.host.E
  have hcard : Nat.card (D.host.E ≃ₐ[D.host.F] D.host.E) = 2 :=
    (IsCMField.isQuadraticExtension (K := D.host.E)).finrank_eq_two' ▸
      IsGalois.card_aut_eq_finrank D.host.F D.host.E
  have huniv : (Finset.univ : Finset (D.host.E ≃ₐ[D.host.F] D.host.E)) =
      {1, IsCMField.complexConj D.host.E} := by
    symm
    apply Finset.eq_of_subset_of_card_le (Finset.subset_univ _)
    rw [Finset.card_univ, ← Nat.card_eq_fintype_card, hcard, Finset.card_pair (Ne.symm hne)]
  have hσ : σ ∈ (Finset.univ : Finset (D.host.E ≃ₐ[D.host.F] D.host.E)) := Finset.mem_univ _
  rw [huniv] at hσ
  simpa using hσ

/-- The place of `F` below `tauE τ`. -/
noncomputable def pl_aux (D : D7) (τ : D.what₂.Tau) : InfinitePlace D.host.F :=
  InfinitePlace.mk ((tauE D τ).comp (algebraMap D.host.F D.host.E))

theorem pl_inj_aux (D : D7) {τ τ' : D.what₂.Tau} (h : pl_aux D τ = pl_aux D τ') : τ = τ' := by
  have : IsCMField D.host.E := D.host.isCMField_hostE
  haveI : FiniteDimensional D.host.F D.host.E := Module.Finite.of_restrictScalars_finite ℚ D.host.F D.host.E
  set cc := IsCMField.complexConj D.host.E
  have hψc : ∀ ψ : D.host.E →+* ℂ, ComplexEmbedding.conjugate (ψ.comp (algebraMap D.host.F D.host.E)) =
      (ψ.comp (cc : D.host.E →+* D.host.E)).comp (algebraMap D.host.F D.host.E) := by
    intro ψ; ext c
    simp only [ComplexEmbedding.conjugate_coe_eq, RingHom.comp_apply]
    show _ = ψ (cc (algebraMap D.host.F D.host.E c))
    rw [IsCMField.complexEmbedding_complexConj]
  -- tauE τ' = tauE τ or tauE τ ∘ cc
  have key : tauE D τ' = tauE D τ ∨ tauE D τ' = (tauE D τ).comp (cc : D.host.E →+* D.host.E) := by
    rcases InfinitePlace.mk_eq_iff.1 h with h1 | h1
    · obtain ⟨σ, hσ⟩ := ComplexEmbedding.exists_comp_symm_eq_of_comp_eq (k := D.host.F) _ _ h1
      rcases gal_two_aux D σ.symm with h2 | h2
      · left; rw [← hσ, h2]; rfl
      · right; rw [← hσ, h2]
    · rw [hψc] at h1
      obtain ⟨σ, hσ⟩ := ComplexEmbedding.exists_comp_symm_eq_of_comp_eq (k := D.host.F) _ _ h1
      rcases gal_two_aux D σ.symm with h2 | h2
      · right; rw [← hσ, h2]; rfl
      · left; rw [← hσ, h2]; ext x
        show tauE D τ (cc (cc x)) = tauE D τ x
        rw [show cc (cc x) = x from IsCMField.complexConj_apply_apply _ x]
  set g := (D.eTau τ).1 with hg
  set g' := (D.eTau τ').1 with hg'
  have hgP : g.1.2 = 1 := (D.eTau τ).2
  have hgP' : g'.1.2 = 1 := (D.eTau τ').2
  have hφinj : Function.Injective D.host.φ₀ := D.host.φ₀.injective
  have htau : ∀ ρ, tauE D ρ = D.host.φ₀.comp (D.host.gal.symm (D.eTau ρ).1 : D.host.E →+* D.host.E) :=
    fun ρ => rfl
  rcases key with k | k
  · have : D.host.gal.symm g' = D.host.gal.symm g := by
      ext x
      apply hφinj
      have := congrArg (fun f : D.host.E →+* ℂ => f x) k
      simpa [htau] using this
    have hgg : g' = g := D.host.gal.symm.injective this
    exact D.eTau.injective (Subtype.ext hgg.symm)
  · exfalso
    have : D.host.gal.symm g' = D.host.gal.symm g * cc.restrictScalars ℚ := by
      ext x
      apply hφinj
      have := congrArg (fun f : D.host.E →+* ℂ => f x) k
      simpa [htau] using this
    have hgg : g' = g * D.host.gal (cc.restrictScalars ℚ) := by
      rw [← MulEquiv.apply_symm_apply D.host.gal g', this, map_mul, MulEquiv.apply_symm_apply]
    have hs := congrArg (fun x => x.1.2) hgg
    rw [hgP'] at hs
    have : (g * D.host.gal (cc.restrictScalars ℚ)).1.2 = g.1.2 * (D.host.gal (cc.restrictScalars ℚ)).1.2 := rfl
    rw [this, hgP, sign_cc_aux, one_mul] at hs
    exact absurd hs (by decide)

open Classical in
theorem theta_e_one_aux (D : D7) (θ : InfFam D) (hθ : IsInfFam θ) (τ : D.what₂.Tau) :
    θ τ ((Pi.single (pl_aux D τ) 1 : InfiniteAdeleRing D.host.F) ⊗ₜ[D.host.F] (1 : D.host.E)) = 1 := by
  classical
  set p := pl_aux D τ
  set e : InfiniteAdeleRing D.host.F := Pi.single p 1 with he
  set x := θ τ ((e : Ainf D.host.F) ⊗ₜ[D.host.F] (1 : D.host.E)) with hx
  have hee : (e : Ainf D.host.F) * e = e := by
    funext v
    show (Pi.single p 1 : InfiniteAdeleRing D.host.F) v * (Pi.single p 1 : InfiniteAdeleRing D.host.F) v =
      (Pi.single p 1 : InfiniteAdeleRing D.host.F) v
    by_cases hv : v = p
    · subst hv; simp
    · simp [hv]
  have hxx : x * x = x := by
    rw [hx, ← map_mul, Algebra.TensorProduct.tmul_mul_tmul, mul_one, hee]
  have h01 : x = 0 ∨ x = 1 := by
    have : x * (x - 1) = 0 := by linear_combination hxx
    rcases mul_eq_zero.1 this with h | h
    · exact Or.inl h
    · exact Or.inr (sub_eq_zero.1 h)
  rcases h01 with h0 | h1
  · exfalso
    set O : Set (Ainf D.host.F) := {y | ‖(y : InfiniteAdeleRing D.host.F) p - 1‖ < 1 / 2} ∩
      {y | ‖θ τ (y ⊗ₜ[D.host.F] (1 : D.host.E))‖ < 1 / 2} with hO
    have hOo : IsOpen O := by
      refine IsOpen.inter ?_ ?_
      · exact isOpen_lt (continuous_norm.comp ((continuous_apply p).sub continuous_const)) continuous_const
      · exact isOpen_lt (continuous_norm.comp (hθ τ).2) continuous_const
    have heO : (e : Ainf D.host.F) ∈ O := by
      refine ⟨?_, ?_⟩
      · show ‖(Pi.single p 1 : InfiniteAdeleRing D.host.F) p - 1‖ < 1 / 2
        simp
      · show ‖x‖ < 1 / 2
        rw [h0]; simp
    obtain ⟨c, hc⟩ := (InfiniteAdeleRing.denseRange_algebraMap D.host.F).exists_mem_open hOo ⟨_, heO⟩
    have h1 := hc.1
    have h2 := hc.2
    simp only [Set.mem_setOf_eq] at h1 h2
    rw [Algebra.algebraMap_eq_smul_one, TensorProduct.smul_tmul, ← Algebra.algebraMap_eq_smul_one,
      (hθ τ).1] at h2
    rw [InfiniteAdeleRing.algebraMap_apply] at h1
    have hn : ‖((c : D.host.F) : p.Completion)‖ = p c := by
      simpa using InfinitePlace.Completion.norm_coe (v := p) ((WithAbs.equiv p.1).symm c)
    have hpc : p c = ‖tauE D τ (algebraMap D.host.F D.host.E c)‖ := InfinitePlace.apply _ _
    have h4 := norm_le_norm_add_norm_sub' (1 : p.Completion) ((c : D.host.F) : p.Completion)
    rw [norm_one, hn] at h4
    have h5 : ‖(1 : p.Completion) - ((c : D.host.F) : p.Completion)‖ < 1 / 2 := by
      rw [norm_sub_rev]; exact h1
    linarith
  · exact h1

open Classical in
theorem theta_e_aux (D : D7) (θ : InfFam D) (hθ : IsInfFam θ) (τ0 τ : D.what₂.Tau) :
    θ τ ((Pi.single (pl_aux D τ0) 1 : InfiniteAdeleRing D.host.F) ⊗ₜ[D.host.F] (1 : D.host.E)) =
      if τ = τ0 then 1 else 0 := by
  classical
  split_ifs with h
  · subst h; exact theta_e_one_aux D θ hθ τ
  · have hne : pl_aux D τ0 ≠ pl_aux D τ := fun h' => h (pl_inj_aux D h').symm
    have hprod : ((Pi.single (pl_aux D τ0) 1 : InfiniteAdeleRing D.host.F) : Ainf D.host.F) *
        (Pi.single (pl_aux D τ) 1 : InfiniteAdeleRing D.host.F) = 0 := by
      funext v
      show (Pi.single (pl_aux D τ0) 1 : InfiniteAdeleRing D.host.F) v *
        (Pi.single (pl_aux D τ) 1 : InfiniteAdeleRing D.host.F) v = (0 : v.Completion)
      by_cases hv : v = pl_aux D τ0
      · subst hv; simp [Pi.single_apply, hne]
      · simp [hv]
    set e0 : Ainf D.host.F := (Pi.single (pl_aux D τ0) 1 : InfiniteAdeleRing D.host.F) with he0
    set e1 : Ainf D.host.F := (Pi.single (pl_aux D τ) 1 : InfiniteAdeleRing D.host.F) with he1
    have hp : e0 * e1 = 0 := hprod
    have h1 : θ τ (e1 ⊗ₜ[D.host.F] (1 : D.host.E)) = 1 := theta_e_one_aux D θ hθ τ
    have key : θ τ (e0 ⊗ₜ[D.host.F] (1 : D.host.E)) * θ τ (e1 ⊗ₜ[D.host.F] (1 : D.host.E)) = 0 := by
      rw [← map_mul, Algebra.TensorProduct.tmul_mul_tmul, mul_one, hp, TensorProduct.zero_tmul, map_zero]
    rw [h1, mul_one] at key
    exact key

theorem tau_sqd_aux (D : D7) (τ : D.what₂.Tau) :
    tauE D τ D.host.sqrtMinusD = Complex.I * (Real.sqrt D.host.d : ℂ) := by
  have hg : (D.eTau τ).1.1.2 = 1 := (D.eTau τ).2
  show D.host.φ₀ (D.host.sigmaOf (D.eTau τ).1 D.host.sqd) = _
  rw [D.host.gal_sqd]
  simp only [Formalism.BasicNotions.Host.sigmaOf, MulEquiv.apply_symm_apply, hg, Units.val_one,
    Int.cast_one, one_mul]
  exact D.host.φ₀_mem


theorem exists_line_aux (D : D7) (θ : InfFam D) (hθ : IsInfFam θ) {m n : ℕ} (τ : D.what₂.Tau)
    (z : Matrix (Fin m) (Fin n) ℂ) : ∃ L : ℝ →+ Mx D m n, IsLineAt θ τ z L := by
  classical
  set e : Ainf D.host.F := (Pi.single (pl_aux D τ) 1 : InfiniteAdeleRing D.host.F) with he
  set sd := Real.sqrt D.host.d with hsd
  have hsd0 : sd ≠ 0 := (Real.sqrt_pos.2 (by exact_mod_cast D.host.hyp.2.1.pos)).ne'
  have hpa : ∀ x y : Ainf D.host.F, pairA D.host.F (x + y) 0 = pairA D.host.F x 0 + pairA D.host.F y 0 :=
    fun x y => Prod.ext rfl (add_zero (0 : Af D.host.F)).symm
  let c : ℝ → Ainf D.host.F → AF D.host.F := fun t a => pairA D.host.F (rho_aux D t * a) 0
  let Lf : ℝ → Mx D m n := fun t => Matrix.of fun i j =>
    pairA D.host.F (rho_aux D (t * (z i j).re) * e) 0 • ((1 : AF D.host.F) ⊗ₜ[D.host.F] (1 : D.host.E)) +
    pairA D.host.F (rho_aux D (t * ((z i j).im / sd)) * e) 0 •
      ((1 : AF D.host.F) ⊗ₜ[D.host.F] D.host.sqd)
  let L : ℝ →+ Mx D m n :=
    { toFun := Lf
      map_zero' := by
        ext i j
        simp only [Lf, Matrix.of_apply, zero_mul, map_zero]
        rw [show pairA D.host.F (0 : Ainf D.host.F) 0 = 0 from rfl, zero_smul, zero_smul, add_zero]
        rfl
      map_add' := by
        intro t t'
        ext i j
        simp only [Lf, Matrix.of_apply, Matrix.add_apply, add_mul, map_add, hpa, add_smul]
        abel }
  have hinf : ∀ (x : Ainf D.host.F) (e' : D.host.E),
      infPart D (pairA D.host.F x 0 ⊗ₜ[D.host.F] e') = x ⊗ₜ[D.host.F] e' := fun _ _ => rfl
  have hfin : ∀ (x : Ainf D.host.F) (e' : D.host.E),
      finPart D (pairA D.host.F x 0 ⊗ₜ[D.host.F] e') = 0 := fun _ e' => TensorProduct.zero_tmul _ e'
  refine ⟨L, ?_, ?_, ?_⟩
  · haveI : ContinuousSMul (AF D.host.F) (AE D) := ModuleTopology.continuousSMul _ _
    have hc : ∀ a : ℝ, Continuous fun t : ℝ => pairA D.host.F (rho_aux D (t * a) * e) 0 := by
      intro a
      show Continuous fun t : ℝ => ((rho_aux D (t * a) * e, (0 : Af D.host.F)) : Ainf D.host.F × Af D.host.F)
      have h1 : Continuous fun t : ℝ => rho_aux D (t * a) * e :=
        ((rho_cont_aux D).comp (continuous_id.mul continuous_const : Continuous fun t : ℝ => t * a)).mul
          continuous_const
      exact h1.prodMk continuous_const
    refine continuous_pi fun i => continuous_pi fun j => ?_
    show Continuous fun t : ℝ =>
      pairA D.host.F (rho_aux D (t * (z i j).re) * e) 0 • ((1 : AF D.host.F) ⊗ₜ[D.host.F] (1 : D.host.E)) +
      pairA D.host.F (rho_aux D (t * ((z i j).im / sd)) * e) 0 • ((1 : AF D.host.F) ⊗ₜ[D.host.F] D.host.sqd)
    have hA : Continuous fun t : ℝ =>
        pairA D.host.F (rho_aux D (t * (z i j).re) * e) 0 • ((1 : AF D.host.F) ⊗ₜ[D.host.F] (1 : D.host.E)) :=
      (hc (z i j).re).smul (continuous_const : Continuous fun _ : ℝ =>
        ((1 : AF D.host.F) ⊗ₜ[D.host.F] (1 : D.host.E) : AE D))
    have hB : Continuous fun t : ℝ =>
        pairA D.host.F (rho_aux D (t * ((z i j).im / sd)) * e) 0 • ((1 : AF D.host.F) ⊗ₜ[D.host.F] D.host.sqd) :=
      (hc ((z i j).im / sd)).smul (continuous_const : Continuous fun _ : ℝ =>
        ((1 : AF D.host.F) ⊗ₜ[D.host.F] D.host.sqd : AE D))
    exact hA.add hB
  · intro t
    ext i j
    simp only [L, Lf, AddMonoidHom.coe_mk, ZeroHom.coe_mk, Matrix.map_apply, Matrix.of_apply, map_add,
      Matrix.zero_apply]
    rw [TensorProduct.smul_tmul', TensorProduct.smul_tmul', smul_eq_mul, smul_eq_mul, mul_one, mul_one]
    rw [hfin, hfin, add_zero]
  · intro t τ'
    have hsplit : ∀ (b : Ainf D.host.F) (e' : D.host.E), θ τ' (b ⊗ₜ e') = θ τ' (b ⊗ₜ 1) * tauE D τ' e' := by
      intro b e'; rw [← (hθ τ').1, ← map_mul, Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
    have hre : ∀ r : ℝ, θ τ' ((rho_aux D r * e) ⊗ₜ[D.host.F] (1 : D.host.E)) =
        (r : ℂ) * (if τ' = τ then 1 else 0) := by
      intro r
      rw [← mul_one (1 : D.host.E), ← Algebra.TensorProduct.tmul_mul_tmul, map_mul, theta_rho_aux D θ hθ,
        he, theta_e_aux D θ hθ τ τ']
    have hs : tauE D τ' D.host.sqd = Complex.I * (sd : ℂ) := tau_sqd_aux D τ'
    have hentry : ∀ i j, compAt θ τ' (L t) i j = ((t * (z i j).re : ℝ) : ℂ) * (if τ' = τ then 1 else 0) +
        ((t * ((z i j).im / sd) : ℝ) : ℂ) * (if τ' = τ then 1 else 0) * (Complex.I * (sd : ℂ)) := by
      intro i j
      simp only [compAt, L, Lf, AddMonoidHom.coe_mk, ZeroHom.coe_mk, Matrix.map_apply, Matrix.of_apply, map_add]
      rw [TensorProduct.smul_tmul', TensorProduct.smul_tmul', smul_eq_mul, smul_eq_mul, mul_one, mul_one]
      rw [hinf, hinf, hsplit _ D.host.sqd, hre, hre, hs]
    by_cases h : τ' = τ
    · rw [if_pos h]
      ext i j
      rw [hentry, if_pos h, Matrix.smul_apply, smul_eq_mul]
      conv_rhs => rw [← Complex.re_add_im (z i j)]
      have hc0 : (sd : ℂ) ≠ 0 := by exact_mod_cast hsd0
      push_cast
      field_simp
    · rw [if_neg h]
      ext i j
      rw [hentry, if_neg h]
      simp
theorem solution (hθ : IsInfFam θ) {m n : ℕ} (τ : D.what₂.Tau) (z : Matrix (Fin m) (Fin n) ℂ) :
    IsLineAt θ τ z (lineAt θ τ z) := by
  exact Classical.epsilon_spec (exists_line_aux D θ hθ τ z)

