-- Prove2me | Definitions.hex_93.hex_be.Def_Formalism_LocalToGlobal_ProjectiveLattices_EquivariantFiniteGroup
-- name    : Formalism_LocalToGlobal_ProjectiveLattices_EquivariantFiniteGroup
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-28T07:24:17.21305+00:00
-- url     : https://prove2.me/theorems/93be3592-c9e6-4c14-99d3-22dd2aa0c6a2
-- title:
--   Equivariant Finite Group
-- statement:
--   Definitions and structural lemmas for Equivariant Finite Group, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/ProjectiveLattices/EquivariantFiniteGroup.lean

import Mathlib
import Definitions.hex_03.hex_a8.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_ModerateCoefficientPositivity
import Definitions.hex_81.hex_06.Def_Formalism_LocalToGlobal_ProjectiveLattices_IsProbabilityMeasureAutQuotientNormalized
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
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
open scoped TensorProduct
open MeasureTheory NumberField Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.L2.Theta ReciprocityTheory.ChartRestriction.G.FD
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace Formalism.L2.Pj
variable {D : D7} {E : Type} [Field E] [NumberField E] [IsCMField E] {r : ℕ} {Comp : Type}
abbrev FDSec (X : Comp → Data E r) : Type := ∀ c, Frame (X c).Ψ r → ℂ
abbrev FPt (X : Comp → Data E r) : Type := Σ c, ((X c).dom : Set (Frame (X c).Ψ r))
def IsHolCusp (X : Comp → Data E r) (la : ∀ c, Wt (X c).Ψ r) (P : FDSec X) : Prop :=
  ∀ c, P c ∈ (X c).SS (la c)
def supE (X : Comp → Data E r) (la : ∀ c, Wt (X c).Ψ r) (P : FDSec X) : ENNReal :=
  ⨆ p : FPt X, ENNReal.ofReal ((X p.1).pnorm (la p.1) (P p.1) p.2)
def supN (X : Comp → Data E r) (la : ∀ c, Wt (X c).Ψ r) (P : FDSec X) : ℝ := (supE X la P).toReal
def holSub (X : Comp → Data E r) (la : ∀ c, Wt (X c).Ψ r) : Submodule ℂ (FDSec X) :=
  Submodule.span ℂ {P | IsHolCusp X la P}
def dmet (n f r : ℕ) : ℝ := Real.exp ((n : ℝ) * f * r * (-(1 / 2) * Real.log (2 * Real.pi)) / 2)
variable (V : HSp D)
def adel {X : Comp → Data E r} (dict : GA D V → Σ c, Frame (X c).Ψ r) (mu : GA D V → ℂ) :
    FDSec X →ₗ[ℂ] (GA D V → ℂ) where
  toFun P := fun g => mu g * P (dict g).1 (dict g).2
  map_add' P Q := by funext g; simp [mul_add]
  map_smul' a P := by funext g; simp [mul_left_comm]
def onQ : (GA D V → ℂ) →ₗ[ℂ] (AutQ V → ℂ) where
  toFun φ := fun q => φ q.out
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
def SS {X : Comp → Data E r} (la : ∀ c, Wt (X c).Ψ r) (dict : GA D V → Σ c, Frame (X c).Ψ r)
    (mu : GA D V → ℂ) : Submodule ℂ (Lp ℂ 2 (muQ1 V)) :=
  Submodule.span ℂ {F | ∃ P : FDSec X, IsHolCusp X la P ∧
    ∃ h : MemLp (onQ V (adel V dict mu P)) 2 (muQ1 V), F = h.toLp _}
variable {K : Type} [Field K] {C : Type} [AddCommGroup C] [Module K C] (σ : K →+* ℂ)
def jFn {X : Comp → Data E r} (rd : C →ₛₗ[σ] FDSec X) (dict : GA D V → Σ c, Frame (X c).Ψ r)
    (mu : GA D V → ℂ) : C →ₛₗ[σ] (AutQ V → ℂ) :=
  (onQ V ∘ₗ adel V dict mu).comp rd
def RdHolCusp {X : Comp → Data E r} (la : ∀ c, Wt (X c).Ψ r) (rd : C →ₛₗ[σ] FDSec X) : Prop :=
  ∀ f, IsHolCusp X la (rd f)
def RdInj {X : Comp → Data E r} (rd : C →ₛₗ[σ] FDSec X) : Prop := Function.Injective rd
def JMemL2 {X : Comp → Data E r} (rd : C →ₛₗ[σ] FDSec X) (dict : GA D V → Σ c, Frame (X c).Ψ r)
    (mu : GA D V → ℂ) : Prop :=
  ∀ f, MemLp (jFn V σ rd dict mu f) 2 (muQ1 V)
def uniformisationL2 {X : Comp → Data E r} (rd : C →ₛₗ[σ] FDSec X) (dict : GA D V → Σ c, Frame (X c).Ψ r)
    (mu : GA D V → ℂ) (h : JMemL2 V σ rd dict mu) : C →ₛₗ[σ] Lp ℂ 2 (muQ1 V) where
  toFun f := (h f).toLp _
  map_add' f g := by
    rw [← MemLp.toLp_add]
    congr 1
    exact map_add _ f g
  map_smul' a f := by
    rw [← MemLp.toLp_const_smul]
    congr 1
    exact map_smulₛₗ _ a f
theorem jL2_mem_span {X : Comp → Data E r} (la : ∀ c, Wt (X c).Ψ r) (rd : C →ₛₗ[σ] FDSec X)
    (dict : GA D V → Σ c, Frame (X c).Ψ r) (mu : GA D V → ℂ) (h : JMemL2 V σ rd dict mu)
    (h1 : RdHolCusp σ la rd) (f : C) : uniformisationL2 V σ rd dict mu h f ∈ SS V la dict mu := Submodule.subset_span ⟨rd f, h1 f, h f, rfl⟩
def jSS {X : Comp → Data E r} (la : ∀ c, Wt (X c).Ψ r) (rd : C →ₛₗ[σ] FDSec X)
    (dict : GA D V → Σ c, Frame (X c).Ψ r) (mu : GA D V → ℂ) (h : JMemL2 V σ rd dict mu)
    (h1 : RdHolCusp σ la rd) : C →ₛₗ[σ] SS V la dict mu :=
  (uniformisationL2 V σ rd dict mu h).codRestrict _ (jL2_mem_span V σ la rd dict mu h h1)
def l2NormAlt {X : Comp → Data E r} (rd : C →ₛₗ[σ] FDSec X) (dict : GA D V → Σ c, Frame (X c).Ψ r)
    (mu : GA D V → ℂ) (h : JMemL2 V σ rd dict mu) (f : C) : ℝ :=
  ‖uniformisationL2 V σ rd dict mu h f‖
def JInj {X : Comp → Data E r} (rd : C →ₛₗ[σ] FDSec X) (dict : GA D V → Σ c, Frame (X c).Ψ r)
    (mu : GA D V → ℂ) (h : JMemL2 V σ rd dict mu) : Prop :=
  ∀ (n : ℕ) (b : Fin n → C), LinearIndependent K b → LinearIndependent ℂ (fun i => uniformisationL2 V σ rd dict mu h (b i))
def L2Definite {X : Comp → Data E r} (rd : C →ₛₗ[σ] FDSec X) (dict : GA D V → Σ c, Frame (X c).Ψ r)
    (mu : GA D V → ℂ) (h : JMemL2 V σ rd dict mu) : Prop :=
  ∀ f, l2NormAlt V σ rd dict mu h f = 0 → f = 0
def FinVol : Prop := muQ V Set.univ ≠ 0 ∧ muQ V Set.univ ≠ ⊤
def archM (th' : Ainf D.host.F ⊗[D.host.F] D.host.E →+* ℂ) (h : GA D V) : Matrix (Fin V.rank) (Fin V.rank) ℂ :=
  (infHom V h).1.map th'
def archMat {X : Comp → Data E r} (th : ∀ c, (X c).Ψ → (Ainf D.host.F ⊗[D.host.F] D.host.E →+* ℂ)) (hr : V.rank = r)
    (x0 : ∀ c, Frame (X c).Ψ r) (h : GA D V) (c : Comp) : Frame (X c).Ψ r :=
  fun τ => ((mat (x0 c) τ)⁻¹ * Matrix.reindex (finCongr hr) (finCongr hr) (archM V (th c τ) h) * mat (x0 c) τ :
    Matrix (Fin r) (Fin r) ℂ)
def DictIsUnif {X : Comp → Data E r} (dict : GA D V → Σ c, Frame (X c).Ψ r) (Kf : Subgroup (GA D V))
    (th : ∀ c, (X c).Ψ → (Ainf D.host.F ⊗[D.host.F] D.host.E →+* ℂ)) (hr : V.rank = r) : Prop :=
  (∀ γ ∈ GQ V, ∀ g, ∃ γ' ∈ (X (dict g).1).Γ, dict (γ * g) = ⟨(dict g).1, lact γ' (dict g).2⟩) ∧
    (∀ k ∈ Kf, ∀ g, ∃ γ' ∈ (X (dict g).1).Γ, dict (g * k) = ⟨(dict g).1, lact γ' (dict g).2⟩) ∧
    (∃ x0 : ∀ c, Frame (X c).Ψ r, (∀ c, x0 c ∈ (X c).dom ∧ ∃ g, dict g = ⟨c, x0 c⟩) ∧
      ∀ g, ∀ h ∈ GinfC V, ∃ γ' ∈ (X (dict g).1).Γ,
        dict (g * h) = ⟨(dict g).1, lact γ' (rmul (dict g).2 (archMat V th hr x0 h (dict g).1))⟩) ∧
    (∀ g, (dict g).2 ∈ (X (dict g).1).dom) ∧
    (∀ c, ∀ x ∈ (X c).dom, ∃ g, ∃ γ ∈ (X c).Γ, ∃ b ∈ Bor (X c).Ψ r, dict g = ⟨c, rmul (lact γ x) b⟩) ∧
    ∀ g g', (∃ γ' ∈ (X (dict g).1).Γ, dict g' = ⟨(dict g).1, lact γ' (dict g).2⟩) →
      ∃ γ ∈ GQ V, ∃ k ∈ Kf, g' = γ * g * k
def repOf {X : Comp → Data E r} (dict : GA D V → Σ c, Frame (X c).Ψ r) (c : Comp) : GA D V :=
  Classical.epsilon fun g => (dict g).1 = c
def detGf {X : Comp → Data E r} (dict : GA D V → Σ c, Frame (X c).Ψ r) (c : Comp) :
    (Af D.host.F ⊗[D.host.F] D.host.E)ˣ :=
  Matrix.GeneralLinearGroup.det (finHom V (repOf V dict c))
def MuUnit {X : Comp → Data E r} (dict : GA D V → Σ c, Frame (X c).Ψ r) (mu : GA D V → ℂ) : Prop :=
  (∀ g g', mu (g * g') = mu g * mu g') ∧ (∀ g, ‖mu g‖ = 1) ∧ (∀ γ ∈ GQ V, mu γ = 1) ∧
    ∀ g τ i, ‖dmin (X (dict g).1).Gm (dict g).2 τ i‖ = 1
def DictTie {X : Comp → Data E r} (la : ∀ c, Wt (X c).Ψ r) (dict : GA D V → Σ c, Frame (X c).Ψ r)
    (mu : GA D V → ℂ) (Kf : Subgroup (GA D V)) (chiK : Kf →* ℂˣ) : Prop :=
  ∀ P : FDSec X, IsHolCusp X la P →
    (∀ γ ∈ GQ V, ∀ g, adel V dict mu P (γ * g) = adel V dict mu P g) ∧
    ∀ k : Kf, ∀ g, adel V dict mu P (g * k) = ((chiK k : ℂˣ) : ℂ) * adel V dict mu P g
def UnifOnto {X : Comp → Data E r} (la : ∀ c, Wt (X c).Ψ r) (rd : C →ₛₗ[σ] FDSec X)
    (dict : GA D V → Σ c, Frame (X c).Ψ r) (mu : GA D V → ℂ) (h : JMemL2 V σ rd dict mu) : Prop :=
  Submodule.span ℂ (Set.range (uniformisationL2 V σ rd dict mu h)) = SS V la dict mu
def EquivariantFiniteGroup {X : Comp → Data E r} (rd : C →ₛₗ[σ] FDSec X) (dict : GA D V → Σ c, Frame (X c).Ψ r)
    (mu : GA D V → ℂ) {G0 : Type} [Group G0] (ρ : G0 →* (C →ₗ[K] C)) (chi : G0 →* Kˣ) (ℓ : G0 → GA D V) :
    Prop :=
  ∀ g f x, adel V dict mu (rd (ρ g f)) x = σ ((chi g : Kˣ) : K) * adel V dict mu (rd f) (x * ℓ g)
def HeckeTie {X : Comp → Data E r} (rd : C →ₛₗ[σ] FDSec X) (dict : GA D V → Σ c, Frame (X c).Ψ r)
    (mu : GA D V → ℂ) {T : Type} (hL : T → C →ₗ[K] C) (R : T → Finset (GA D V)) : Prop :=
  ∀ t f x, adel V dict mu (rd (hL t f)) x = ∑ γ ∈ R t, adel V dict mu (rd f) (x * γ)
end Formalism.L2.Pj


