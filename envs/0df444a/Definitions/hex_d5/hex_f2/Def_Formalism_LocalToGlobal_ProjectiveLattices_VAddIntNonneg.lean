-- Prove2me | Definitions.hex_d5.hex_f2.Def_Formalism_LocalToGlobal_ProjectiveLattices_VAddIntNonneg
-- name    : Formalism_LocalToGlobal_ProjectiveLattices_VAddIntNonneg
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-28T08:58:06.786849+00:00
-- url     : https://prove2.me/theorems/d5f2d1c6-9723-55c5-96dd-e8aee429e02f
-- title:
--   VAdd Int Nonneg
-- statement:
--   Definitions and structural lemmas for VAdd Int Nonneg, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/ProjectiveLattices/VAddIntNonneg.lean

import Definitions.hex_ea.hex_74.Def_Formalism_LocalToGlobal_ProjectiveLattices_PartitionExtendByZeroAntitone
import Definitions.hex_45.hex_bb.Def_Formalism_LocalToGlobal_ProjectiveLattices_ErealAddIInf
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_5c.hex_ec.Thm_Formalism_L2_Pj_incG_indep
import Theorems.hex_4d.hex_d5.Thm_Formalism_L2_Pj_incG_inj
import Theorems.hex_6a.hex_55.Thm_Formalism_L2_Pj_incG_mul
import Theorems.hex_46.hex_c8.Thm_Formalism_L2_Pj_vG_add
import Theorems.hex_97.hex_23.Thm_Formalism_L2_Pj_vG_incG
import Theorems.hex_3e.hex_fd.Thm_Formalism_L2_Pj_vG_mul
import Theorems.hex_ec.hex_1f.Thm_Formalism_L2_Pj_vG_ne_bot
import Theorems.hex_56.hex_f8.Thm_Formalism_L2_Pj_vG_smul
import Theorems.hex_9b.hex_e3.Thm_Formalism_L2_Pj_vG_zero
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
namespace Formalism.L2.Pj
open Formalism.BasicNotions Formalism.MainNotions NumberField IsDedekindDomain
section One
variable {K : Type} [Field K] [NumberField K] {R : Type} [CommRing R] [Algebra K R]
structure IsVal (la : HeightOneSpectrum (𝓞 K)) (v : R → EReal) : Prop where
  zero : v 0 = ⊤
  ne_bot : ∀ r, v r ≠ ⊥
  add : ∀ r s, min (v r) (v s) ≤ v (r + s)
  smul : ∀ (a : K) r, a ≠ 0 → v (a • r) = (((vAdd la a : ℤ) : ℝ) : EReal) + v r
  mul : ∀ r s, v (r * s) = v r + v s
structure IsNormOn (C : Submodule K R) (σ : K →+* ℂ) (N : R → ℝ) : Prop where
  nonneg : ∀ f ∈ C, 0 ≤ N f
  defin : ∀ f ∈ C, N f = 0 → f = 0
  smul : ∀ (a : K), ∀ f ∈ C, N (a • f) = ‖σ a‖ * N f
  add : ∀ f ∈ C, ∀ g ∈ C, N (f + g) ≤ N f + N g
theorem vAdd_int_nonneg (la : HeightOneSpectrum (𝓞 K)) {a : 𝓞 K} (ha : (a : K) ≠ 0) : 0 ≤ vAdd la (a : K) := by
  unfold vAdd
  have h1 := la.valuation_le_one (K := K) a
  have h2 : (la.valuation K) (a : K) ≠ 0 := (Valuation.ne_zero_iff _).mpr ha
  have h3 := (WithZero.log_le_log h2 one_ne_zero).mpr h1
  rw [WithZero.log_one] at h3
  omega
variable [Algebra (𝓞 K) R] [IsScalarTower (𝓞 K) K R]
def latOf (C : Submodule K R) (Vs : HeightOneSpectrum (𝓞 K) → Set (R → EReal))
    (hV : ∀ la, ∀ v ∈ Vs la, IsVal la v) : Submodule (𝓞 K) C where
  carrier := {F | ∀ la, ∀ v ∈ Vs la, 0 ≤ v F}
  zero_mem' := fun la v hv => by
    change 0 ≤ v 0
    rw [(hV la v hv).zero]; exact le_top
  add_mem' := fun {F F'} hF hF' la v hv => (le_min (hF la v hv) (hF' la v hv)).trans ((hV la v hv).add _ _)
  smul_mem' := fun a F hF la v hv => by
    have h1 : ((a • F : C) : R) = (a : K) • (F : R) := (algebraMap_smul K a (F : R)).symm
    rw [h1]
    by_cases ha : (a : K) = 0
    · rw [ha, zero_smul, (hV la v hv).zero]; exact le_top
    · rw [(hV la v hv).smul _ _ ha]
      refine add_nonneg ?_ (hF la v hv)
      exact_mod_cast vAdd_int_nonneg la ha
end One
variable {D : D7}
abbrev Deg (D : D7) (j : ℕ) : Type :=
  (D.what₂.Tau → Fin (D.R.sigW j).1 → ℕ) × (D.what₂.Tau → Fin (D.R.sigW j).2 → ℕ) × ℕ
def deg {j : ℕ} (w : WeightFamilies.Wt D j) : Deg D j := (w.aP, w.aM, w.n)
theorem deg_inj {j : ℕ} : Function.Injective (deg (D := D) (j := j)) := by
  rintro ⟨a1, b1, _, _, n1, _⟩ ⟨a2, b2, _, _, n2, _⟩ h
  simp only [deg, Prod.mk.injEq] at h
  obtain ⟨rfl, rfl, rfl⟩ := h
  rfl
theorem deg_wadd {j : ℕ} (w w' : WeightFamilies.Wt D j) : deg (WeightAlgebra.wadd w w') = deg w + deg w' := rfl
section Rec
variable {K : Type} [Field K] [NumberField K] (eO : 𝓞 K ≃+* D.what₂.O)
  {R : ℕ → Type} [∀ j, CommRing (R j)] [∀ j, Algebra K (R j)] [∀ j, Algebra (𝓞 K) (R j)]
  [∀ j, IsScalarTower (𝓞 K) K (R j)] (C : ∀ j, WeightFamilies.Wt D j → Submodule K (R j))
def cutR (j : ℕ) (w : WeightFamilies.Wt D j) : Submodule K (R j) := C j w ⊓ ⨅ _ : ¬ InR D j, ⊥
omit [NumberField K] [∀ j, Algebra (𝓞 K) (R j)] [∀ j, IsScalarTower (𝓞 K) K (R j)] in
theorem cutR_le (j : ℕ) (w : WeightFamilies.Wt D j) : cutR C j w ≤ C j w := inf_le_left
omit [NumberField K] [∀ j, Algebra (𝓞 K) (R j)] [∀ j, IsScalarTower (𝓞 K) K (R j)] in
theorem cutR_eq {j : ℕ} (h : InR D j) (w : WeightFamilies.Wt D j) : cutR C j w = C j w := by simp [cutR, h]
omit [NumberField K] [∀ j, Algebra (𝓞 K) (R j)] [∀ j, IsScalarTower (𝓞 K) K (R j)] in
theorem cutR_out {j : ℕ} (h : ¬ InR D j) (w : WeightFamilies.Wt D j) : cutR C j w = ⊥ := by simp [cutR, h]
omit [NumberField K] [∀ j, Algebra (𝓞 K) (R j)] [∀ j, IsScalarTower (𝓞 K) K (R j)] in
theorem cutR_zero {j : ℕ} (h : ¬ InR D j) {w : WeightFamilies.Wt D j} (F : cutR C j w) : F = 0 := by
  apply Subtype.ext
  have := F.2
  simpa [cutR_out C h w] using this
open Classical in

def cutN (N : ∀ j, WeightFamilies.Wt D j → (K →+* ℂ) → R j → ℝ) (j : ℕ) (w : WeightFamilies.Wt D j) (σ : K →+* ℂ)
    (F : cutR C j w) : ℝ := if InR D j then N j w σ F else 0
section Norm
variable {C} {N : ∀ j, WeightFamilies.Wt D j → (K →+* ℂ) → R j → ℝ}
  (hN : ∀ j, InR D j → ∀ w σ, IsNormOn (C j w) σ (N j w σ))
include hN
omit [∀ j, Algebra (𝓞 K) (R j)] [∀ j, IsScalarTower (𝓞 K) K (R j)]
theorem cutN_nonneg (j w σ) (F : cutR C j w) : 0 ≤ cutN C N j w σ F := by
  unfold cutN; split_ifs with h
  · exact (hN j h w σ).nonneg _ (cutR_le C j w F.2)
  · exact le_rfl
theorem cutN_smul (j w σ) (a : K) (F : cutR C j w) : cutN C N j w σ (a • F) = ‖σ a‖ * cutN C N j w σ F := by
  unfold cutN; split_ifs with h
  · exact (hN j h w σ).smul a _ (cutR_le C j w F.2)
  · simp
theorem cutN_eq_zero (j w σ) (F : cutR C j w) : cutN C N j w σ F = 0 ↔ F = 0 := by
  constructor
  · intro h0
    by_cases h : InR D j
    · unfold cutN at h0; rw [if_pos h] at h0
      exact Subtype.ext ((hN j h w σ).defin _ (cutR_le C j w F.2) h0)
    · exact cutR_zero C h F
  · rintro rfl
    have := cutN_smul hN j w σ 0 0
    simpa using this
theorem cutN_add (j w σ) (F G : cutR C j w) : cutN C N j w σ (F + G) ≤ cutN C N j w σ F + cutN C N j w σ G := by
  unfold cutN; split_ifs with h
  · exact (hN j h w σ).add _ (cutR_le C j w F.2) _ (cutR_le C j w G.2)
  · simp
end Norm
variable (hfd : ∀ j, InR D j → ∀ w, FiniteDimensional K (C j w))
  (Vs : ∀ j, HeightOneSpectrum (𝓞 K) → Set (R j → EReal)) (hV : ∀ j la, ∀ v ∈ Vs j la, IsVal la v)
  (Ns Nl : ∀ j, WeightFamilies.Wt D j → (K →+* ℂ) → R j → ℝ)
  (hNs : ∀ j, InR D j → ∀ w σ, IsNormOn (C j w) σ (Ns j w σ))
  (hNl : ∀ j, InR D j → ∀ w σ, IsNormOn (C j w) σ (Nl j w σ))
  (hle : ∀ j, InR D j → ∀ w σ, ∀ f ∈ C j w, Nl j w σ f ≤ Ns j w σ f)
  (Cu : ℕ → Type) (Xc : ∀ j, Cu j → Submodule (𝓞 D.host.E) (Fin (WeightFamilies.rho D j) → D.host.E))
  (hXc : ∀ j c, Submodule.IsLattice D.host.E (Xc j c))
  (FJ : ∀ j (c : Cu j), WeightFamilies.ExpoSet D (Xc j c) → WeightFamilies.Wt D j → Type)
  [∀ j c χ w, AddCommGroup (FJ j c χ w)] [∀ j c χ w, Module K (FJ j c χ w)]
  (sg : ∀ j (c : Cu j) (χ : WeightFamilies.ExpoSet D (Xc j c)) (w : WeightFamilies.Wt D j), C j w →ₗ[K] FJ j c χ w)
@[reducible] def mkB : WeightFamilies.Prov D where
  KO := K
  eO := eO
  Cusp j w := cutR C j w
  fdC j w := by
    by_cases h : InR D j
    · rw [cutR_eq C h]; exact hfd j h w
    · rw [cutR_out C h]; infer_instance
  Mlat j w := latOf (cutR C j w) (Vs j) (hV j)
  supN := cutN C Ns
  supN_nonneg := cutN_nonneg hNs
  supN_eq_zero := cutN_eq_zero hNs
  supN_smul := cutN_smul hNs
  supN_add := cutN_add hNs
  l2NormAlt := cutN C Nl
  l2Norm_nonneg_bis := cutN_nonneg hNl
  l2Norm_eq_zero_iff := cutN_eq_zero hNl
  l2Norm_smul_alt := cutN_smul hNl
  l2Norm_add_le' := cutN_add hNl
  l2Norm_le_supNorm_alt j w σ F := by
    unfold cutN; split_ifs with h
    · exact hle j h w σ _ (cutR_le C j w F.2)
    · exact le_rfl
  Cu := Cu
  Xc := Xc
  Xc_lat := hXc
  FJt := FJ
  sg j c χ w := (sg j c χ w).comp (Submodule.inclusion (cutR_le C j w))
def spanIn (j : ℕ) (w : WeightFamilies.Wt D j) (s : Set (R j)) : Submodule (𝓞 K) (cutR C j w) :=
  (Submodule.span (𝓞 K) s).comap ((cutR C j w).subtype.restrictScalars (𝓞 K))
def mkX (P : ModuliIntegralCharts.Prov D) (j : ℕ) (hj : InR D j)
    (hmul : ∀ w w', ∀ f ∈ C j w, ∀ g ∈ C j w', f * g ∈ C j (WeightAlgebra.wadd w w'))
    (dat : P.Dat) (hrk : j < D.R.m → P.rk dat = D.R.r) (hjj : j < D.R.m → P.jj dat = (D.R.sigW j).1)
    (Pt : HeightOneSpectrum (𝓞 K) → Type)
    (p66 : ∀ la, Pt la → (P.loc dat (WeightAlgebra.resCh la)).Pt (P.loc dat (WeightAlgebra.resCh la)).YY)
    (pv : ∀ la, Pt la → R j → EReal) (hpv : ∀ la y, IsVal la (pv la y))
    (hlat : ∀ w, ∀ f ∈ C j w, (∀ la, ∀ v ∈ Vs j la, 0 ≤ v f) ↔ ∀ la y, 0 ≤ pv la y f)
    (th sh : WeightFamilies.Wt D j → Set (R j)) :
    WeightAlgebra.PJ D (mkB eO C hfd Vs hV Ns Nl hNs hNl hle Cu Xc hXc FJ sg) P j where
  Forms := AddMonoidAlgebra (R j) (Deg D j)
  inc w := incG deg (cutR C j) w
  inc_inj w := incG_inj deg (cutR C j) w
  inc_indep := incG_indep deg (cutR C j) deg_inj
  inc_mul w w' F G :=
    ⟨⟨_, by rw [cutR_eq C hj]; exact hmul w w' _ (cutR_le C j w F.2) _ (cutR_le C j w' G.2)⟩,
      incG_mul deg (cutR C j) (deg_wadd w w') F G _⟩
  dat := dat
  dat_rk := hrk
  dat_jj := hjj
  Pt := Pt
  pt66 := p66
  vAt la y := vG (pv la y)
  vAt_zero la y := vG_zero (hpv la y).zero
  vAt_ne_bot la y := vG_ne_bot (hpv la y).zero (hpv la y).ne_bot
  vAt_add la y := vG_add (hpv la y).add
  vAt_smul la y a F ha := vG_smul (fun r => (hpv la y).smul a r ha) F
  vAt_mul la y := vG_mul deg (cutR C j) (hpv la y).zero (hpv la y).mul
  Mlat_eq w F := by
    refine (hlat w _ (cutR_le C j w F.2)).trans (forall_congr' fun la => forall_congr' fun y => ?_)
    rw [vG_incG deg (cutR C j) (hpv la y).zero]
  thAll w := spanIn C j w (th w)
  shortTh w := spanIn C j w (sh w)
end Rec
end Formalism.L2.Pj


