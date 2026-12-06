-- Prove2me | solution 1 for GlobalTheory.HolDict.TransvCusp.zCusp_adel
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-06T05:33:33.090481+00:00
-- url     : https://prove2.me/submissions/f9a29553-136a-4b65-9f53-da0e8a9d587b

import Mathlib
import Definitions.hex_12.hex_d1.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsSmoothVector
import Definitions.hex_79.hex_02.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsArchimedeanLiftUnitaryGroupProduct
import Definitions.hex_6e.hex_37.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagDomainFramesEqGramFramesUnitary
import Definitions.hex_e0.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HolomorphicAdelicFormOfBoundedSectionStatement
import Definitions.hex_0b.hex_53.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdelicTransvectionSubgroupEqAdelesClosed
import Definitions.hex_6e.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TransvectionSubgroupCocompactHaarFundamentalDomaStatement
import Definitions.hex_b2.hex_36.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_AdelicUnitaryTopology
import Definitions.hex_ad.hex_69.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_PeriodLatticeCountable
import Definitions.hex_cf.hex_95.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_LatticeSpanMembership
import Definitions.hex_3c.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdelicCuspFormTransvectionConstantTermsZero
import Theorems.hex_3b.hex_6f.Thm_Formalism_L2_Pj_adel_muPin
import Theorems.hex_1a.hex_83.Thm_GlobalTheory_HolDict_FdDom_dom_iff_frDoms
import Theorems.hex_d1.hex_f5.Thm_GlobalTheory_HolDict_TransvCusp_archM_mul
import Theorems.hex_5c.hex_81.Thm_GlobalTheory_HolDict_TransvCusp_exists_isIso
import Theorems.hex_eb.hex_21.Thm_GlobalTheory_HolDict_TransvCusp_exists_mean_zero
import Theorems.hex_70.hex_6b.Thm_GlobalTheory_HolDict_TransvCusp_exists_rat
import Theorems.hex_da.hex_02.Thm_GlobalTheory_HolDict_TransvCusp_flowMat_eq_transv
import Theorems.hex_1b.hex_17.Thm_GlobalTheory_HolDict_TransvCusp_mul_transv
import Theorems.hex_89.hex_02.Thm_GlobalTheory_HolDict_TransvCusp_setIntegral_eq_zero_of_means
import Theorems.hex_84.hex_7a.Thm_GlobalTheory_HolDict_TransvGroup_transvection_group
import Theorems.hex_31.hex_3e.Thm_GlobalTheory_Mem_AdelicGroupTop_adelic_unitary_topology
import Theorems.hex_d1.hex_5b.Thm_GlobalTheory_RealLift_exists_real_lift
import Theorems.hex_ae.hex_2d.Thm_GlobalTheory_T_holomorphicAdelicForm_of_boundedSection
import Theorems.hex_37.hex_14.Thm_GlobalTheory_T_transvectionSubgroup_cocompact_haar_fundamentalDomain
import Theorems.hex_bb.hex_3f.Thm_ReciprocityTheory_ChartRestriction_G_FD_EmbeddingHermitianPairs_det_flowMat
import Theorems.hex_1e.hex_c8.Thm_ReciprocityTheory_ChartRestriction_G_FD_EmbeddingHermitianPairs_flowMat_mul
import Theorems.hex_96.hex_14.Thm_ReciprocityTheory_ChartRestriction_G_FD_EmbeddingHermitianPairs_flow_flow
import Theorems.hex_1d.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_FD_TransvectionPeriodicity_flow_real_mem_dom
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain MeasureTheory Matrix Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Lev Formalism.IndefR.Datum Formalism.L2.Pj Formalism.IndefR.FWT Formalism.IndefR GlobalTheory.HolDict
open scoped TensorProduct InnerProductSpace ContDiff Pointwise
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.HolDict GlobalTheory.HolDict.TransvCusp
open ReciprocityTheory.ChartRestriction.G.FD
theorem solution : ∀ (D : D7) (θ : InfFam D) (V : HSp D) (S : D.what₂.Tau → SPar) (M : DSModel V S) (w : D.what₂.Tau → Fin V.rank → ℤ) (r : ℕ) (hr : V.rank = r) (Comp : Type) (X : Comp → ReciprocityTheory.ChartRestriction.G.FD.Data D.host.E r) (la : ∀ k, ReciprocityTheory.ChartRestriction.G.FD.Wt (X k).Ψ r) (dict : GA D V → Σ k, ReciprocityTheory.ChartRestriction.G.FD.Frame (X k).Ψ r) (mu : GA D V → ℂ) (c : Comp → ℂ) (Kf : Subgroup (GA D V)), HolShape M → GoodDict θ M w hr X la dict mu c Kf → ∀ P : FDSec X, IsHolCusp X la P → ZCusp V (adel V dict (muPin V dict mu c) P) := by
  intro D θ V S M w r hr Comp X la dict mu c Kf hM hG P hP ξ hξ μ 𝓕 hμ h𝓕 g
  subst hr
  have hθ := hG.inf
  obtain ⟨⟨hleft, ⟨U, hU, hlev⟩, hcont⟩, ⟨C, hC⟩, -, -⟩ :=
    GlobalTheory.T.holomorphicAdelicForm_of_boundedSection D θ V S M w _ rfl Comp X la dict mu c Kf hM hG P fun k => (hP k).1
  set φ := adel V dict (muPin V dict mu c) P with hφ
  obtain ⟨-, -, -, hB, hT, -, hQ⟩ := GlobalTheory.Mem.AdelicGroupTop.adelic_unitary_topology D V
  obtain ⟨L, hL1, -, hLc, hLU, hLL, -, -, -, hH⟩ := GlobalTheory.RealLift.exists_real_lift D θ V hθ
  obtain ⟨⟨eZ, -⟩, -, hZ1, hZ2, -⟩ := GlobalTheory.HolDict.TransvGroup.transvection_group D θ V hθ ξ hξ
  obtain ⟨-, hfin, hdec⟩ := GlobalTheory.T.transvectionSubgroup_cocompact_haar_fundamentalDomain D θ V hθ ξ hξ
  obtain ⟨e, he, -, -⟩ := FdDom.dom_iff_frDoms D θ V S M w _ rfl Comp X la dict mu c Kf hM hG (dict g).1
  have hcomm : ∀ a b : ZI V ξ, a * b = b * a := fun a b => by
    obtain ⟨a, rfl⟩ := eZ.surjective a
    obtain ⟨b, rfl⟩ := eZ.surjective b
    rw [← map_mul, ← map_mul, mul_comm]
  obtain ⟨γ, hγ, hfr, hbase⟩ := hG.base.2.2 g
  obtain ⟨m, hm, hγm⟩ := exists_rat hθ hγ
  have hGm : (X (dict g).1).Gm = -V.gramᵀ := (hG.model _).1
  obtain ⟨N, hN, hiso⟩ := exists_isIso (X (dict g).1) hGm hξ hm
  set ξ' := (N : D.host.E) • (m.1 *ᵥ ξ) with hξ'
  obtain ⟨th, -, -, -, -, hdom, -⟩ := hG.unif
  obtain ⟨B, hB0, hBt, hmean⟩ := exists_mean_zero (X (dict g).1) (la _) (hP _) hiso

  let T : D.what₂.Tau → ℝ → Mt V.rank := fun ρ t =>
    1 + ((t : ℂ) * Complex.I) • vecMulVec (fun i => tauE D ρ (ξ i)) (star (fun i => tauE D ρ (ξ i)) ᵥ* gramAt D V ρ)
  let κ : D.what₂.Tau → ℝ := fun ρ => (X (dict g).1).c (e ρ) * N ^ 2
  have hκ : ∀ ρ, κ ρ ≠ 0 := fun ρ => by
    have h1 : (e ρ).1 (X (dict g).1).ξ0 ≠ 0 := (map_ne_zero _).2 (X (dict g).1).ξ0_ne
    have h2 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hN.ne'
    simp only [κ, Data.c]
    positivity
  have hAT : ∀ ρ (s : ℝ), archM V (θ ρ) γ * T ρ (κ ρ * s) = (X (dict g).1).flowMat ξ' (e ρ) s * archM V (θ ρ) γ := by
    intro ρ s
    rw [mul_transv (hLU γ ρ), flowMat_eq_transv _ hGm ξ' (e ρ) s N (archM V (θ ρ) γ *ᵥ fun i => tauE D ρ (ξ i)), he]
    · simp only [κ, Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_natCast]
      rfl
    · intro i
      rw [he, hγm, hξ', Pi.smul_apply, smul_eq_mul, map_mul, map_natCast, RingHom.map_mulVec]
      rfl
  have hAdet : ∀ ρ, (archM V (θ ρ) γ).det ≠ 0 := fun ρ h0 => by
    have h1 : (archM V (θ ρ) γ)ᴴ * gramAt D V ρ * archM V (θ ρ) γ = gramAt D V ρ := hLU γ ρ
    have h2 := congrArg Matrix.det h1
    rw [Matrix.det_mul, h0, mul_zero] at h2
    exact (hH ρ).2 h2.symm

  have hval : ∀ v ∈ GinfC V, ∀ s : (X (dict g).1).Ψ → ℝ,
      (∀ ρ, archM V (θ ρ) γ * archM V (θ ρ) v = (X (dict g).1).flowMat ξ' (e ρ) (s (e ρ)) * archM V (θ ρ) γ) →
      φ (v * g) = c (dict g).1 * mu g * P (dict g).1 ((X (dict g).1).flow ξ' (fun τ => (s τ : ℂ)) (dict g).2) := by
    intro v hv s hs
    have hv' : g⁻¹ * v * g ∈ GinfC V := (MonoidHom.normal_ker (finHom V)).conj_mem' v hv g
    obtain ⟨γ', hγ', x, hx, hxm⟩ := hbase _ hv'
    have e1 : g * (g⁻¹ * v * g) = v * g := by group
    have e2 : γ * g * (g⁻¹ * v * g) = γ * v * g := by group
    rw [e1] at hx
    rw [e2] at hxm
    have hxf : x = (X (dict g).1).flow ξ' (fun τ => (s τ : ℂ)) (dict g).2 := by
      funext τ
      obtain ⟨ρ, rfl⟩ := e.surjective τ
      have h1 : mat x (e ρ) = archM V (θ ρ) (γ * v * g) * x0Mat M ρ := hxm ρ _ (he ρ)
      have h2 : mat (dict g).2 (e ρ) = archM V (θ ρ) (γ * g) * x0Mat M ρ := hfr ρ _ (he ρ)
      change mat x (e ρ) = _ * mat (dict g).2 (e ρ)
      rw [h1, h2, archM_mul, archM_mul, archM_mul, hs]
      simp only [Matrix.mul_assoc]
    have hmu : mu v = 1 := by
      obtain ⟨ee, hee, -⟩ := hG.wt
      rw [hee v hv]
      refine Finset.prod_eq_one fun ρ _ => ?_
      have h1 := congrArg Matrix.det (hs ρ)
      rw [Matrix.det_mul, Matrix.det_mul, EmbeddingHermitianPairs.det_flowMat _ hiso.2.1, mul_comm] at h1
      rw [mul_right_cancel₀ (hAdet ρ) h1, _root_.one_zpow]
    have hxd : x ∈ (X (dict g).1).dom := hxf ▸ TransvectionPeriodicity.flow_real_mem_dom _ hiso.2.1 s _ (hdom g)
    rw [hφ, adel_muPin, hx, hG.muUnit.1, hmu, one_mul]
    change _ * P (dict g).1 (lact γ' x) = _
    rw [(hP _).1.1.2.2 γ' hγ' x hxd, hG.chi _ γ' hγ', one_mul, hxf]

  let tv : ((X (dict g).1).Ψ → ℝ) → D.what₂.Tau → Mt V.rank := fun s ρ => T ρ (κ ρ * s (e ρ))
  have htv : ∀ s, tv s ∈ UG (gramAt D V) ∧ L (tv s) ∈ ZI V ξ := fun s => by
    obtain ⟨z, hz, hz', hzm⟩ := hZ2 (tv s) fun ρ => ⟨_, rfl⟩
    have : tv s = fun τ => archM V (θ τ) z := funext fun τ => (hzm τ).symm
    rw [this, hLL z hz']
    exact ⟨hLU z, hz⟩
  have htc : Continuous tv := by
    refine continuous_pi fun ρ => ?_
    simp only [tv, T]
    fun_prop
  let u : ((X (dict g).1).Ψ → ℝ) → ZI V ξ := fun s => ⟨L (tv s), (htv s).2⟩
  have hu : Continuous u := (hLc.comp_continuous htc fun s => (htv s).1).subtype_mk _
  have : Countable ((GQ V).subgroupOf (ZI V ξ)) :=
    Function.Injective.countable (f := fun a => (⟨a.1.1, a.2⟩ : GQ V)) fun a b h =>
      Subtype.ext (Subtype.ext (congrArg (fun y : GQ V => (y : GA D V)) h))
  refine setIntegral_eq_zero_of_means hcomm _ μ 𝓕 h𝓕 (hfin μ 𝓕 hμ h𝓕).2 (fun z => φ ((z : GA D V) * g))
    (hcont.comp (continuous_subtype_val.mul continuous_const)) C (fun z => hC _) (fun a ha z => ?_) u hu B hB0 hBt fun z => ?_
  · change φ ((a : GA D V) * z * g) = _
    rw [mul_assoc]
    exact hleft _ ha _
  · obtain ⟨γ₁, hγ₁, hγ₁', v, hv, hv', k, -, hk, hkU, ez⟩ :=
      hdec (U.comap (MulAut.conj g⁻¹).toMonoidHom) (hU.preimage (by
        change Continuous fun k : GA D V => g⁻¹ * k * g⁻¹⁻¹
        fun_prop)) z z.2
    choose t ht using hZ1 v hv
    let s₀ : (X (dict g).1).Ψ → ℝ := fun τ => t (e.symm τ) / κ (e.symm τ)
    have key : ∀ s, φ (((u s * z : ZI V ξ) : GA D V) * g) = c (dict g).1 * mu g *
        P (dict g).1 ((X (dict g).1).flow ξ' (fun τ => (s τ : ℂ))
          ((X (dict g).1).flow ξ' (fun τ => (s₀ τ : ℂ)) (dict g).2)) := fun s => by
      have h1 : L (tv s) * γ₁ = γ₁ * L (tv s) := congrArg Subtype.val (hcomm (u s) ⟨γ₁, hγ₁⟩)
      have h2 : ((u s * z : ZI V ξ) : GA D V) * g = γ₁ * (L (tv s) * v * g * (g⁻¹ * k * g⁻¹⁻¹)) := by
        change L (tv s) * z * g = _
        rw [ez, ← mul_assoc, ← mul_assoc, h1]
        group
      have hk' : g⁻¹ * k * g⁻¹⁻¹ ∈ GfC V := (MonoidHom.normal_ker (infHom V)).conj_mem k hk g⁻¹
      rw [h2, hleft _ hγ₁', hlev (g⁻¹ * k * g⁻¹⁻¹) hkU hk', hval _ (mul_mem (hL1 _ (htv s).1).1 hv') (s + s₀),
        EmbeddingHermitianPairs.flow_flow _ hiso.2.1]
      · congr 3
        funext τ
        simp
      · intro ρ
        have h3 : archM V (θ ρ) v = T ρ (κ ρ * s₀ (e ρ)) := by
          rw [ht ρ]
          simp only [s₀, Equiv.symm_apply_apply, mul_div_cancel₀ _ (hκ ρ)]
          rfl
        rw [archM_mul, (hL1 _ (htv s).1).2, h3, ← Matrix.mul_assoc, hAT, Matrix.mul_assoc, hAT, ← Matrix.mul_assoc,
          EmbeddingHermitianPairs.flowMat_mul _ hiso.2.1, Pi.add_apply, Complex.ofReal_add]
    simp only [key]
    rw [integral_const_mul]
    exact mul_eq_zero_of_right _ (hmean _ (TransvectionPeriodicity.flow_real_mem_dom _ hiso.2.1 s₀ _ (hdom g)))
