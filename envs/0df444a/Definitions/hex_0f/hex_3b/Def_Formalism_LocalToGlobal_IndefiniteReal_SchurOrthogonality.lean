-- Prove2me | Definitions.hex_0f.hex_3b.Def_Formalism_LocalToGlobal_IndefiniteReal_SchurOrthogonality
-- name    : Formalism_LocalToGlobal_IndefiniteReal_SchurOrthogonality
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-28T16:07:57.920836+00:00
-- url     : https://prove2.me/theorems/0f3bf065-7318-5b8f-9a45-6ea080122283
-- title:
--   Schur Orthogonality
-- statement:
--   Definitions and structural lemmas for Schur Orthogonality, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/SchurOrthogonality.lean

import Definitions.hex_eb.hex_9d.Def_Formalism_LocalToGlobal_IndefiniteReal_ScalarOnPartsFull
import Definitions.hex_d1.hex_06.Def_Formalism_LocalToGlobal_IndefiniteReal_HaarTransfer_SchurClosable
import Definitions.hex_c7.hex_5b.Def_Formalism_LocalToGlobal_IndefiniteReal_SmExpSmulContDiff
import Definitions.hex_2b.hex_a6.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BridgeCSchur
import Definitions.hex_00.hex_20.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_SchurClosable
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_a1.hex_e4.Thm_ReciprocityTheory_Gal_LocalEulerCharAt_restrict
import Theorems.hex_5c.hex_0c.Thm_ReciprocityTheory_Gal_LocalEulerChar_restrict
import Theorems.hex_a4.hex_3e.Thm_ReciprocityTheory_Gal_LocalFinitenessAt_restrict
import Theorems.hex_0f.hex_e4.Thm_ReciprocityTheory_Gal_LocalFiniteness_restrict
import Theorems.hex_90.hex_48.Thm_ReciprocityTheory_Gal_LocalTateDualityAt_restrict
import Theorems.hex_e9.hex_4c.Thm_ReciprocityTheory_Gal_LocalTateDuality_restrict
import Theorems.hex_5d.hex_e8.Thm_ReciprocityTheory_Gal_UnramifiedOrthogonalityAt_restrict
import Theorems.hex_16.hex_c8.Thm_ReciprocityTheory_Gal_UnramifiedOrthogonality_restrict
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
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory Matrix
open Formalism.L2.Theta Formalism.IndefR.Mult
open Filter Topology
open scoped InnerProductSpace ContDiff TensorProduct
namespace Formalism.IndefR.SchurOrthogonalityAlt
attribute [local instance] Formalism.BasicNotions.Host.cmStar
section Alg
end Alg
section L2
variable {α : Type*} [MeasurableSpace α] {ν : Measure α}
def toL2 {X : Type*} [AddCommGroup X] [Module ℂ X] (L : X →ₗ[ℂ] (α → ℂ)) (hL : ∀ w, MemLp (L w) 2 ν) :
    X →ₗ[ℂ] Lp ℂ 2 ν where
  toFun w := (hL w).toLp (L w)
  map_add' x y := by
    rw [← MemLp.toLp_add]
    exact MemLp.toLp_congr _ _ (Filter.EventuallyEq.of_eq (map_add L x y))
  map_smul' c x := by
    rw [RingHom.id_apply, ← MemLp.toLp_const_smul]
    exact MemLp.toLp_congr _ _ (Filter.EventuallyEq.of_eq (map_smul L c x))
end L2
section Sob
variable {n : ℕ} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  {Lie : Set (Matrix (Fin n) (Fin n) ℂ)} {σ : Matrix (Fin n) (Fin n) ℂ → (H →L[ℂ] H)}
end Sob
variable {D : D7} {V : HSp D} {S : D.what₂.Tau → SPar}
def Gt (V : HSp D) (τ : D.what₂.Tau) : Subgroup (GL (Fin V.rank) ℂ) where
  carrier := {u | ((u : GL (Fin V.rank) ℂ) : Matrix (Fin V.rank) (Fin V.rank) ℂ) ∈ Formalism.QuantumDeterminants.UH (gramAt D V τ)}
  one_mem' := by
    show (1 : Matrix (Fin V.rank) (Fin V.rank) ℂ)ᴴ * gramAt D V τ * 1 = gramAt D V τ
    simp
  mul_mem' {a b} ha hb := by
    have ha' : (a : Matrix (Fin V.rank) (Fin V.rank) ℂ)ᴴ * gramAt D V τ * a = gramAt D V τ := ha
    have hb' : (b : Matrix (Fin V.rank) (Fin V.rank) ℂ)ᴴ * gramAt D V τ * b = gramAt D V τ := hb
    show (((a * b : GL (Fin V.rank) ℂ)) : Matrix (Fin V.rank) (Fin V.rank) ℂ)ᴴ * gramAt D V τ *
      ((a * b : GL (Fin V.rank) ℂ) : Matrix (Fin V.rank) (Fin V.rank) ℂ) = gramAt D V τ
    rw [Units.val_mul]
    generalize (a : Matrix (Fin V.rank) (Fin V.rank) ℂ) = A at ha' ⊢
    generalize (b : Matrix (Fin V.rank) (Fin V.rank) ℂ) = B at hb' ⊢
    calc (A * B)ᴴ * gramAt D V τ * (A * B) = Bᴴ * (Aᴴ * gramAt D V τ * A) * B := by
          simp only [conjTranspose_mul, Matrix.mul_assoc]
      _ = gramAt D V τ := by rw [ha', hb']
  inv_mem' {a} ha := by
    have ha' : (a : Matrix (Fin V.rank) (Fin V.rank) ℂ)ᴴ * gramAt D V τ * a = gramAt D V τ := ha
    show (((a⁻¹ : GL (Fin V.rank) ℂ) : Matrix (Fin V.rank) (Fin V.rank) ℂ))ᴴ * gramAt D V τ *
      ((a⁻¹ : GL (Fin V.rank) ℂ) : Matrix (Fin V.rank) (Fin V.rank) ℂ) = gramAt D V τ
    have hi : (a : Matrix (Fin V.rank) (Fin V.rank) ℂ) *
        ((a⁻¹ : GL (Fin V.rank) ℂ) : Matrix (Fin V.rank) (Fin V.rank) ℂ) = 1 := a.mul_inv
    generalize ((a⁻¹ : GL (Fin V.rank) ℂ) : Matrix (Fin V.rank) (Fin V.rank) ℂ) = b at hi ⊢
    generalize (a : Matrix (Fin V.rank) (Fin V.rank) ℂ) = A at ha' hi
    calc bᴴ * gramAt D V τ * b = bᴴ * (Aᴴ * gramAt D V τ * A) * b := by rw [ha']
      _ = (A * b)ᴴ * gramAt D V τ * (A * b) := by simp only [conjTranspose_mul, Matrix.mul_assoc]
      _ = gramAt D V τ := by rw [hi]; simp
abbrev gm {τ : D.what₂.Tau} (g : Gt V τ) : Matrix (Fin V.rank) (Fin V.rank) ℂ :=
  ((g : GL (Fin V.rank) ℂ) : Matrix (Fin V.rank) (Fin V.rank) ℂ)
theorem gm_mem {τ : D.what₂.Tau} (g : Gt V τ) : gm g ∈ Formalism.QuantumDeterminants.UH (gramAt D V τ) := g.2
theorem fr_mul_inv (M : DSModel V S) (τ : D.what₂.Tau) : M.fr τ * (M.fr τ)⁻¹ = 1 :=
  Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).1 (M.fr_unit τ))
theorem fr_inv_mul (M : DSModel V S) (τ : D.what₂.Tau) : (M.fr τ)⁻¹ * M.fr τ = 1 :=
  Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).1 (M.fr_unit τ))
theorem conj_mem (M : DSModel V S) (τ : D.what₂.Tau) {g : Matrix (Fin V.rank) (Fin V.rank) ℂ}
    (hg : g ∈ Formalism.QuantumDeterminants.UH (gramAt D V τ)) : M.fr τ * g * (M.fr τ)⁻¹ ∈ UJset (M.ε τ) := by
  have hG := M.fr_gram τ
  have hQ : gᴴ * gramAt D V τ * g = gramAt D V τ := hg
  have hinv := fr_mul_inv M τ
  show (M.fr τ * g * (M.fr τ)⁻¹)ᴴ * Formalism.REAL.Jm (M.ε τ) * (M.fr τ * g * (M.fr τ)⁻¹) = Formalism.REAL.Jm (M.ε τ)
  calc (M.fr τ * g * (M.fr τ)⁻¹)ᴴ * Formalism.REAL.Jm (M.ε τ) * (M.fr τ * g * (M.fr τ)⁻¹)
      = ((M.fr τ)⁻¹)ᴴ * (gᴴ * ((M.fr τ)ᴴ * Formalism.REAL.Jm (M.ε τ) * M.fr τ) * g) * (M.fr τ)⁻¹ := by
        simp only [conjTranspose_mul, Matrix.mul_assoc]
    _ = ((M.fr τ)⁻¹)ᴴ * ((M.fr τ)ᴴ * Formalism.REAL.Jm (M.ε τ) * M.fr τ) * (M.fr τ)⁻¹ := by rw [hG, hQ]
    _ = (M.fr τ * (M.fr τ)⁻¹)ᴴ * Formalism.REAL.Jm (M.ε τ) * (M.fr τ * (M.fr τ)⁻¹) := by
        simp only [conjTranspose_mul, Matrix.mul_assoc]
    _ = Formalism.REAL.Jm (M.ε τ) := by rw [hinv]; simp
def piR (M : DSModel V S) (τ : D.what₂.Tau) : Gt V τ →* (M.H τ →L[ℂ] M.H τ) where
  toFun g := M.rep τ (gm g)
  map_one' := by
    show M.σ τ (M.fr τ * 1 * (M.fr τ)⁻¹) = 1
    rw [Matrix.mul_one, fr_mul_inv]
    exact (M.ds τ).2.2.1.1.1
  map_mul' a b := by
    show M.σ τ (M.fr τ * (gm a * gm b) * (M.fr τ)⁻¹) = (M.σ τ (M.fr τ * gm a * (M.fr τ)⁻¹)) *
      (M.σ τ (M.fr τ * gm b * (M.fr τ)⁻¹))
    have e : M.fr τ * (gm a * gm b) * (M.fr τ)⁻¹ =
        (M.fr τ * gm a * (M.fr τ)⁻¹) * (M.fr τ * gm b * (M.fr τ)⁻¹) := by
      calc M.fr τ * (gm a * gm b) * (M.fr τ)⁻¹ = M.fr τ * gm a * 1 * gm b * (M.fr τ)⁻¹ := by
            simp only [Matrix.mul_one, Matrix.mul_assoc]
        _ = M.fr τ * gm a * ((M.fr τ)⁻¹ * M.fr τ) * gm b * (M.fr τ)⁻¹ := by rw [fr_inv_mul]
        _ = _ := by simp only [Matrix.mul_assoc]
    rw [e, ContinuousLinearMap.mul_def]
    exact (M.ds τ).2.2.1.1.2 _ (conj_mem M τ (gm_mem a)) _ (conj_mem M τ (gm_mem b))
variable (M : DSModel V S)
variable (θ : D.what₂.Tau → (Ainf D.host.F ⊗[D.host.F] D.host.E →+* ℂ))
def MultiplicitySquareIntegrable (J : Set (GA D V)) (χ : GA D V → ℂ) (μ : Measure (GA D V)) (𝓕 : Set (GA D V)) : Prop :=
  IsInfFam θ → μ.IsHaarMeasure → IsFundamentalDomain (GQ V) 𝓕 μ →
    ∀ T, IsMultMap θ M J χ T → ∀ v, MemLp (T v) 2 (μ.restrict 𝓕)
variable (V) in

def RightRegularUnitary (μ : Measure (GA D V)) (𝓕 : Set (GA D V)) : Prop :=
  IsInfFam θ → μ.IsHaarMeasure → IsFundamentalDomain (GQ V) 𝓕 μ → ∀ τ,
    ∃ π' : Gt V τ →* (Lp ℂ 2 (μ.restrict 𝓕) →L[ℂ] Lp ℂ 2 (μ.restrict 𝓕)), (∀ g f, ‖π' g f‖ = ‖f‖) ∧
      ∀ g (F : GA D V → ℂ), (∀ γ ∈ GQ V, ∀ x, F (γ * x) = F x) → ∀ hF : MemLp F 2 (μ.restrict 𝓕),
        ∃ hF' : MemLp (rTr V (atTau θ V τ (gm g)) F) 2 (μ.restrict 𝓕),
          π' g (hF.toLp F) = hF'.toLp (rTr V (atTau θ V τ (gm g)) F)
def ClosableInSquareIntegrable (μ : Measure (GA D V)) (𝓕 : Set (GA D V)) : Prop :=
  IsInfFam θ → μ.IsHaarMeasure → IsFundamentalDomain (GQ V) 𝓕 μ →
    ∀ τ (A : M.sm τ →ₗ[ℂ] (GA D V → ℂ)) (hA : ∀ w, MemLp (A w) 2 (μ.restrict 𝓕)),
      (∀ w, ∀ γ ∈ GQ V, ∀ x, A w (γ * x) = A w x) →
      (∀ g ∈ Formalism.QuantumDeterminants.UH (gramAt D V τ), ∀ w w' : M.sm τ, (w' : M.H τ) = M.rep τ g w →
        A w' = rTr V (atTau θ V τ g) (A w)) →
      (∀ x, ∃ ℓ : M.H τ →ₗ[ℂ] ℂ, Sobolev₂ (lieAt V τ) (M.rep τ) ℓ ∧ ∀ w : M.sm τ, ℓ w = A w x) →
      (∀ w, Continuous (A w)) →
      ∀ (u : ℕ → M.sm τ) (y : Lp ℂ 2 (μ.restrict 𝓕)), Tendsto (fun n => (u n : M.H τ)) atTop (𝓝 0) →
        Tendsto (fun n => (hA (u n)).toLp (A (u n))) atTop (𝓝 y) → y = 0
open Classical in

structure GoodMap (θ : D.what₂.Tau → (Ainf D.host.F ⊗[D.host.F] D.host.E →+* ℂ)) (M : DSModel V S)
    (μ : Measure (GA D V)) (𝓕 : Set (GA D V)) (T : MMap M) : Prop where
  l2 : ∀ v, MemLp (T v) 2 (μ.restrict 𝓕)
  left : ∀ v, ∀ γ ∈ GQ V, ∀ x, T v (γ * x) = T v x
  equiv : ∀ τ, ∀ g ∈ Formalism.QuantumDeterminants.UH (gramAt D V τ), ∀ (v : M.Vec) (w : M.sm τ),
    (w : M.H τ) = M.rep τ g (v τ) → T (Function.update v τ w) = rTr V (atTau θ V τ g) (T v)
  cont : ∀ τ (v : M.Vec) (x : GA D V), ∃ ℓ : M.H τ →ₗ[ℂ] ℂ, Sobolev₂ (lieAt V τ) (M.rep τ) ℓ ∧
    ∀ w : M.sm τ, ℓ w = T (Function.update v τ w) x
  cv : ∀ v, Continuous (T v)
variable {M θ} {J : Set (GA D V)} {χ : GA D V → ℂ} {μ : Measure (GA D V)} {𝓕 : Set (GA D V)}
end Formalism.IndefR.SchurOrthogonalityAlt


