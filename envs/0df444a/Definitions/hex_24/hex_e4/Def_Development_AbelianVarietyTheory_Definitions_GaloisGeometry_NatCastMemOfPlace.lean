-- Prove2me | Definitions.hex_24.hex_e4.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_NatCastMemOfPlace
-- name    : Development_AbelianVarietyTheory_Definitions_GaloisGeometry_NatCastMemOfPlace
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-04T06:39:14.181091+00:00
-- url     : https://prove2.me/theorems/24e42109-456d-500d-a3dd-426d6f953e99
-- title:
--   Nat Cast Mem Of Place
-- statement:
--   Definitions and structural lemmas for Nat Cast Mem Of Place, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/GaloisGeometry/NatCastMemOfPlace.lean

import Mathlib
import Definitions.hex_93.hex_ca.Def_Formalism_LocalToGlobal_PairingIndexBounds_OrthogonalChartLevels_FdOfCharts
import Definitions.hex_0b.hex_da.Def_Formalism_LocalToGlobal_GroupLattices_PendingLemmas_InvarianceRepresentativesLaw
import Theorems.hex_13.hex_3a.Thm_Formalism_FrobeniusOrbits_Final_conj
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_86.hex_f2.Thm_Formalism_L2_G_Pend_gamAt_one
import Theorems.hex_d2.hex_c0.Thm_Formalism_L2_G_Pend_kapG_one
import Theorems.hex_a1.hex_e4.Thm_Formalism_L2_Host_algC_coe
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
import Theorems.hex_50.hex_bb.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_Rep_ne_zero
import Theorems.hex_4a.hex_e7.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_TmLin_apply
import Theorems.hex_64.hex_3b.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_TminusLin_apply
import Theorems.hex_8f.hex_d5.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_TtLinF_apply
import Theorems.hex_4f.hex_7c.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_TtLin_apply
import Theorems.hex_ab.hex_c8.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_TtuLin_apply
import Theorems.hex_ae.hex_1c.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_ZopLin_apply
import Theorems.hex_27.hex_da.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_ecalLin_apply
import Theorems.hex_de.hex_ec.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_vEqK_ne_zero
import Theorems.hex_df.hex_d7.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_yvLin_apply
import Theorems.hex_58.hex_a0.Thm_Formalism_MainNotions_G_HEv_ne_zero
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
attribute [local simp] Formalism.H.dualEquiv_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.HC.HostRaw.jOf_coe
attribute [local simp] Formalism.L2.Host.algC_coe
attribute [local simp] Formalism.L2.Host.jOf_coe
attribute [local simp] Formalism.L2.Host.restr_apply
attribute [local simp] Formalism.MainNotions.FormalGroupSystem.Pf.TmLin_apply
attribute [local simp] Formalism.MainNotions.FormalGroupSystem.Pf.TminusLin_apply
attribute [local simp] Formalism.MainNotions.FormalGroupSystem.Pf.TtLinF_apply
attribute [local simp] Formalism.MainNotions.FormalGroupSystem.Pf.TtLin_apply
attribute [local simp] Formalism.MainNotions.FormalGroupSystem.Pf.TtuLin_apply
attribute [local simp] Formalism.MainNotions.FormalGroupSystem.Pf.ZopLin_apply
attribute [local simp] Formalism.MainNotions.FormalGroupSystem.Pf.ecalLin_apply
attribute [local simp] Formalism.MainNotions.FormalGroupSystem.Pf.yvLin_apply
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
namespace GlobalTheory.TwU
open Formalism.BasicNotions NumberField IsDedekindDomain Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.FormalGroupSystem Formalism.L2.G.Pend Formalism.L2.Ker Formalism.L2.PairingIndexBounds.F
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
def DatLoc (D : D7) (cc : Ideal (𝓞 D.host.K)) {a b : ℕ} (SS : Finset (HeightOneSpectrum (𝓞 D.host.E))) (cl : ℕ)
    (N : Submodule (𝓞 D.host.E) (Fin a → D.host.E)) (N' : Submodule (𝓞 D.host.E) (Fin b → D.host.E))
    (Ξ : Formalism.L2.Col.HomE D.host.E a b → ℂ) : Prop :=
  ∀ x x' : Formalism.L2.Col.HomE D.host.E a b,
    (∀ P ∈ SS, ((cl : D.host.E)⁻¹ • (x - x')) ∈ Formalism.HermitianLatticesTheory.localization₂ P.asIdeal (perO (aaOf D cc) N N')) → Ξ x = Ξ x'
section Law
variable {p : ℕ} [Fact p.Prime] (X : Sys p) (Kc : Type) [Field Kc] [Algebra (FormalGroupSystem.K0 p) Kc] [Algebra X.G.Kf Kc]
def KapLawLt (Th : ∀ j, X.Lt j → X.Lt (j + 1) → MvPowerSeries (X.ZA j) Kc) : Prop :=
  ∀ j < X.mm, ∀ (c : X.Lv.comp j) (L : (X.Pj j).Tup) (La' : X.Lt (j + 1)) (γ : (X.Lv.lev j c).Γ),
    (X.Pj j).IsLatTup L → (X.Pj (j + 1)).IsLatTup La'.2 →
    Th j (c, (X.Lv.lev j c).smul γ L) La' =
      MvPowerSeries.C ((kapG X Kc j c γ)⁻¹) * SA X Kc j (gamAt X j c γ) (Th j (c, L) La')
end Law
section Data
variable {p : ℕ} [Fact p.Prime] {D : D7} (X : Sys p) (E : CEmb X.G)
  (pos : (Σ v : X.Pl, Fin (X.G.P.n' v)) ≃ D.what₂.Tau) (fd : FData X D)
  {cc : Ideal (𝓞 D.host.K)} {δ : ℂ} (B : Base D cc δ) (χ : TaylorLogMetric.IdE D → ℂ) (lam : TaylorLogMetric.Qbar →+* ℂ_[p])
  (SS : Finset (HeightOneSpectrum (𝓞 D.host.E))) (cl : ℕ)
  (Ξ₀ : ∀ j, X.Lt j → X.Lt (j + 1) → Formalism.L2.Col.HomE D.host.E ((X.Pj j).m + 1) ((X.Pj (j + 1)).m + 1) → ℂ)
  (muT : ℕ → (D.host.E ⊗[D.host.F] FiniteAdeleRing (𝓞 D.host.F) D.host.F)ˣ → ℂ)
  (ρ : ∀ v : X.Pl, D.host.E →+* X.G.P.Qq v)
def xiM (j : ℕ) (La : X.Lt j) (La' : X.Lt (j + 1)) : Formalism.L2.Col.HomE D.host.E ((X.Pj j).m + 1) ((X.Pj (j + 1)).m + 1) → ℂ :=
  movD (Ξ₀ j La La') (fd.trG j La) (fd.trG (j + 1) La')
def scal0 (j : ℕ) (La : X.Lt j) (La' : X.Lt (j + 1)) : ℂ :=
  muT (j + 1) (fd.dt (j + 1) La') * (muT (j + 1) (fd.dt j La))⁻¹ *
    χ (TaylorLogMetric.detId D (StandardLatticesGL3.stdL D _) (fd.kerN j La)) ^ (-(((j * (X.t + 1) / 2 : ℕ) : ℤ))) *
    χ (TaylorLogMetric.detId D (StandardLatticesGL3.stdL D _) (fd.kerN (j + 1) La')) ^ ((((j + 1) * (X.t + 1) / 2 : ℕ) : ℤ))
def pPow (j : ℕ) (La : X.Lt j) (La' : X.Lt (j + 1)) : ℂ_[p] :=
  (p : ℂ_[p]) ^ (∑ v : X.Pl, X.vm v (j + 1) * (len X v (j + 1) La'.2 - len X v j La.2))
def LamPos : Prop :=
  ∀ v s x, TaylorLogMetric.lamC lam (TaylorLogMetric.embT D (pos ⟨v, s⟩) x) = twG X E v s (ρ v (if IsOddPos s then D.host.conj x else x))
def PairOK : Prop :=
  ∀ j < X.mm, ∀ (La : X.Lt j) (La' : X.Lt (j + 1)), (X.Pj j).IsLatTup La.2 → (X.Pj (j + 1)).IsLatTup La'.2 →
    TaylorLogMetric.admitted D _ _ (fd.kerN j La) (fd.kerN (j + 1) La') ∧
    DatLoc D cc SS cl (fd.kerN j La) (fd.kerN (j + 1) La') (xiM X fd Ξ₀ j La La') ∧
    Differentiable ℂ (kerTh B χ SS cl (fd.kerN j La) (fd.kerN (j + 1) La') (xiM X fd Ξ₀ j La La')) ∧
    TaylorLogMetric.CoefIn D (kerTh B χ SS cl (fd.kerN j La) (fd.kerN (j + 1) La') (xiM X fd Ξ₀ j La La')) TaylorLogMetric.Qbar ∧
    scal0 X fd χ muT j La La' ∈ TaylorLogMetric.Qbar ∧
    Base.chiFac χ _ _ (fd.kerN j La) (fd.kerN (j + 1) La') ∈ TaylorLogMetric.Qbar ∧
    Base.chiFac χ _ _ (fd.kerN j La) (fd.kerN (j + 1) La') ≠ 0 ∧
    ∀ v : X.Pl, IsUnit (fd.frM j La v).det ∧ IsUnit (fd.frM (j + 1) La' v).det ∧
      Submodule.span (X.G.P.W v) ((fun x k => ρ v (x k)) '' (fd.kerN j La : Set (Fin ((X.Pj j).m + 1) → D.host.E))) =
        (X.latAt v j La.2).map (((fd.frM j La v).mulVecLin).restrictScalars (X.G.P.W v)) ∧
      Submodule.span (X.G.P.W v) ((fun x k => ρ v (x k)) '' (fd.kerN (j + 1) La' : Set (Fin ((X.Pj (j + 1)).m + 1) → D.host.E))) =
        (X.latAt v (j + 1) La'.2).map (((fd.frM (j + 1) La' v).mulVecLin).restrictScalars (X.G.P.W v))
def MoveTie : Prop :=
  letI := wittFractionAlgebraCp p
  letI := algKfC E
  ∀ j < X.mm, ∀ (c : X.Lv.comp j) (L : (X.Pj j).Tup) (La' : X.Lt (j + 1)) (γ : (X.Lv.lev j c).Γ),
    (X.Pj j).IsLatTup L → (X.Pj (j + 1)).IsLatTup La'.2 →
    ∃ (e : Matrix (Fin ((X.Pj j).m + 1)) (Fin ((X.Pj j).m + 1)) D.host.E) (cΞ : ℂ), e * star e = 1 ∧
      (∀ v, fd.frM j (c, (X.Lv.lev j c).smul γ L) v * (gamAt X j c γ v : Matrix _ _ _) = e.map (ρ v) * fd.frM j (c, L) v) ∧
      fd.kerN j (c, (X.Lv.lev j c).smul γ L) = SDLat.smulLat e (fd.kerN j (c, L)) ∧ cΞ ∈ TaylorLogMetric.Qbar ∧
      (∀ x, xiM X fd Ξ₀ j (c, (X.Lv.lev j c).smul γ L) La' x = cΞ * xiM X fd Ξ₀ j (c, L) La' (x ∘ₗ Matrix.toLin' e)) ∧
      pPow X j (c, (X.Lv.lev j c).smul γ L) La' * TaylorLogMetric.lamC lam (scal0 X fd χ muT j (c, (X.Lv.lev j c).smul γ L) La' *
          (Base.chiFac χ _ _ (fd.kerN j (c, (X.Lv.lev j c).smul γ L)) (fd.kerN (j + 1) La'))⁻¹ * cΞ) =
        (kapG X ℂ_[p] j c γ)⁻¹ * (pPow X j (c, L) La' * TaylorLogMetric.lamC lam (scal0 X fd χ muT j (c, L) La' *
          (Base.chiFac χ _ _ (fd.kerN j (c, L)) (fd.kerN (j + 1) La'))⁻¹))
def AwayTie (v : X.Pl) (j : ℕ) : Prop :=
  ∃ P : HeightOneSpectrum (𝓞 D.host.E), GL3Theta.SplitP D P ∧
    Formalism.HermitianLatticesTheory.localization₂ P.asIdeal (D.host.AA0 : Submodule (𝓞 D.host.E) D.host.E) = Formalism.HermitianLatticesTheory.localization₂ P.asIdeal (1 : Submodule (𝓞 D.host.E) D.host.E) ∧ P ∉ SS ∧ Formalism.L2.Col.conjPrime₂ P ∉ SS ∧
    ((cl : ℕ) : 𝓞 D.host.E) ∉ P.asIdeal ∧ ((cl : ℕ) : 𝓞 D.host.E) ∉ (Formalism.L2.Col.conjPrime₂ P).asIdeal ∧
    (∀ x : 𝓞 D.host.E, ∃ y : X.G.P.W v, ρ v x = algebraMap _ _ y ∧ (x ∈ P.asIdeal ↔ (p : X.G.P.W v) ∣ y)) ∧
    (∀ (y : X.G.P.W v) (n : ℕ), ∃ (x : 𝓞 D.host.E) (z : X.G.P.W v), ρ v x = algebraMap _ _ (y + (p : X.G.P.W v) ^ n * z)) ∧
    ∃ u u' : X.G.Kf, X.vEqK u 0 ∧ X.vEqK u' 0 ∧
      ∀ (La Lb : X.Lt j) (La' Lb' : X.Lt (j + 1)), (X.Pj j).IsLatTup La.2 → (X.Pj (j + 1)).IsLatTup La'.2 →
        (X.Pj j).IsLatTup Lb.2 → (X.Pj (j + 1)).IsLatTup Lb'.2 → aw X v j La La' = aw X v j Lb Lb' →
        GL3Theta.EqOff D P (fd.kerN j La) (fd.kerN j Lb) ∧ GL3Theta.EqOff D P (fd.kerN (j + 1) La') (fd.kerN (j + 1) Lb') ∧
        fd.frM j La = fd.frM j Lb ∧ fd.frM (j + 1) La' = fd.frM (j + 1) Lb' ∧
        xiM X fd Ξ₀ j La La' = xiM X fd Ξ₀ j Lb Lb' ∧
        pPow X j La La' * TaylorLogMetric.lamC lam (scal0 X fd χ muT j La La') * E.iK (u ^ len X v j Lb.2 * u' ^ len X v (j + 1) Lb'.2) =
          pPow X j Lb Lb' * TaylorLogMetric.lamC lam (scal0 X fd χ muT j Lb Lb') * E.iK (u ^ len X v j La.2 * u' ^ len X v (j + 1) La'.2)
end Data
section DatLocApi
variable {D : D7} {cc : Ideal (𝓞 D.host.K)} {a b : ℕ} {SS : Finset (HeightOneSpectrum (𝓞 D.host.E))} {cl : ℕ}
  {N : Submodule (𝓞 D.host.E) (Fin a → D.host.E)} {N' : Submodule (𝓞 D.host.E) (Fin b → D.host.E)}
theorem DatLoc.comp {Ξ : Formalism.L2.Col.HomE D.host.E a b → ℂ} (h : DatLoc D cc SS cl N N' Ξ) (f : ℂ → ℂ) :
    DatLoc D cc SS cl N N' fun x => f (Ξ x) :=
  fun x x' hx => congrArg f (h x x' hx)
end DatLocApi
section LawApi
variable {p : ℕ} [Fact p.Prime] {X : Sys p} {Kc : Type} [Field Kc] [Algebra (FormalGroupSystem.K0 p) Kc] [Algebra X.G.Kf Kc]
end LawApi
section DataApi
variable {p : ℕ} [Fact p.Prime] {D : D7} (X : Sys p) (E : CEmb X.G)
  (pos : (Σ v : X.Pl, Fin (X.G.P.n' v)) ≃ D.what₂.Tau) (fd : FData X D)
  {cc : Ideal (𝓞 D.host.K)} {δ : ℂ} (B : Base D cc δ) (χ : TaylorLogMetric.IdE D → ℂ) (lam : TaylorLogMetric.Qbar →+* ℂ_[p])
  (SS : Finset (HeightOneSpectrum (𝓞 D.host.E))) (cl : ℕ)
  (Ξ₀ : ∀ j, X.Lt j → X.Lt (j + 1) → Formalism.L2.Col.HomE D.host.E ((X.Pj j).m + 1) ((X.Pj (j + 1)).m + 1) → ℂ)
  (muT : ℕ → (D.host.E ⊗[D.host.F] FiniteAdeleRing (𝓞 D.host.F) D.host.F)ˣ → ℂ)
  (ρ : ∀ v : X.Pl, D.host.E →+* X.G.P.Qq v)
example (j : ℕ) (c : X.Lv.comp j) (L : (X.Pj j).Tup) (La' : X.Lt (j + 1)) :
    letI := wittFractionAlgebraCp p
    letI := algKfC E
    (∀ v, fd.frM j (c, (X.Lv.lev j c).smul 1 L) v * (gamAt X j c 1 v : Matrix _ _ _) =
      (1 : Matrix _ _ D.host.E).map (ρ v) * fd.frM j (c, L) v) ∧
    pPow X j (c, (X.Lv.lev j c).smul 1 L) La' * TaylorLogMetric.lamC lam (scal0 X fd χ muT j (c, (X.Lv.lev j c).smul 1 L) La' *
        (Base.chiFac χ _ _ (fd.kerN j (c, (X.Lv.lev j c).smul 1 L)) (fd.kerN (j + 1) La'))⁻¹ * 1) =
      (kapG X ℂ_[p] j c 1)⁻¹ * (pPow X j (c, L) La' * TaylorLogMetric.lamC lam (scal0 X fd χ muT j (c, L) La' *
        (Base.chiFac χ _ _ (fd.kerN j (c, L)) (fd.kerN (j + 1) La'))⁻¹)) := by
  let _ := wittFractionAlgebraCp p
  let _ := algKfC E
  have hp : (p : ℂ_[p]) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  rw [lsmul_one, kapG_one X ℂ_[p] hp, gamAt_one]
  refine ⟨fun v => ?_, by rw [mul_one, inv_one, one_mul]⟩
  rw [Matrix.map_one _ (map_zero _) (map_one _)]
  simp
example {a b : ℕ} (e : Matrix (Fin a) (Fin a) D.host.E) (N : Submodule (𝓞 D.host.E) (Fin a → D.host.E))
    (N' : Submodule (𝓞 D.host.E) (Fin b → D.host.E)) (x : Formalism.L2.Col.HomE D.host.E a b) :
    x ∈ homO (SDLat.smulLat e N) N' ↔ x ∘ₗ Matrix.toLin' e ∈ homO N N' :=
  ⟨fun h y hy => h _ ⟨y, hy, rfl⟩, fun h _ ⟨y, hy, hy'⟩ => hy' ▸ h y hy⟩
example (j : ℕ) (La : X.Lt j) (La' : X.Lt (j + 1)) (h : fd.trG j La = LinearEquiv.refl _ _)
    (h' : fd.trG (j + 1) La' = LinearEquiv.refl _ _) : xiM X fd Ξ₀ j La La' = Ξ₀ j La La' := by
  unfold xiM
  rw [h, h']
  rfl
end DataApi
end GlobalTheory.TwU
end


