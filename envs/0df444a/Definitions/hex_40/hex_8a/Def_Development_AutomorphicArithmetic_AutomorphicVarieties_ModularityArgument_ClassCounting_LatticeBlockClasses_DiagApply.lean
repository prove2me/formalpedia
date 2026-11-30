-- Prove2me | Definitions.hex_40.hex_8a.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_ClassCounting_LatticeBlockClasses_DiagApply
-- name    : Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_ClassCounting_LatticeBlockClasses_DiagApply
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-29T15:30:28.925134+00:00
-- url     : https://prove2.me/theorems/408afe00-9fb0-5865-9463-dd551e597177
-- title:
--   Diag Apply
-- statement:
--   Definitions and structural lemmas for Diag Apply, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/ModularityArgument/ClassCounting/LatticeBlockClasses/DiagApply.lean

import Definitions.hex_e1.hex_f1.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_ClassCounting_LemmaKOfSteps
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_ef.hex_47.Thm_GlobalTheory_CycInertial_coe_gen
import Theorems.hex_ac.hex_bf.Thm_KStar_Schema_IsCost_map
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
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] GlobalTheory.CycInertial.coe_gen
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
open NumberField IsDedekindDomain Polynomial
namespace UpperTheory.V.ZK.Cl
variable {L F : Type} [Field L] [NumberField L] [Field F] [NumberField F] [Algebra L F] {J : Type}
abbrev GG (L F : Type) [Field L] [Field F] [Algebra L F] (J : Type) : Type := (J → F) ≃ₗ[L] (J → F)
def InLat (𝔞 : J → HeightOneSpectrum (𝓞 F) →₀ ℤ) (x : J → F) : Prop :=
  ∀ j P, P.valuation F (x j) ≤ WithZero.exp (-𝔞 j P)
def InLoc (b : 𝓞 L) (x : J → F) : Prop :=
  ∀ j (P : HeightOneSpectrum (𝓞 F)), algebraMap (𝓞 L) (𝓞 F) b ∉ P.asIdeal → P.valuation F (x j) ≤ 1
def StabP (L : Type) [Field L] [Algebra L F] (p : (J → F) → Prop) : Subgroup (GG L F J) where
  carrier := {g | ∀ x, p x ↔ p (g x)}
  one_mem' := fun _ => Iff.rfl
  mul_mem' := fun {g h} hg hh x => (hh x).trans (hg (h x))
  inv_mem' := fun {g} hg x => by
    have := hg (g⁻¹ x)
    rw [show g (g⁻¹ x) = x from g.apply_symm_apply x] at this
    exact this.symm
abbrev GLoc (F : Type) [Field F] [NumberField F] [Algebra L F] (J : Type) (b : 𝓞 L) : Subgroup (GG L F J) :=
  StabP L (InLoc (F := F) (J := J) b)
def diag (L : Type) [Field L] [Algebra L F] : (J → Fˣ) →* GG L F J where
  toFun u := (LinearEquiv.piCongrRight fun j => DistribMulAction.toLinearEquiv L F (u j))
  map_one' := by ext; simp
  map_mul' a b := by ext; simp [mul_smul]
def toF (ζ : (𝓞 F)ˣ) : Fˣ := Units.map (algebraMap (𝓞 F) F : 𝓞 F →* F) ζ
theorem toF_pow {ζ : (𝓞 F)ˣ} {q : ℕ} (h : ζ ^ q = 1) : toF ζ ^ q = 1 := by rw [toF, ← map_pow, h, map_one]
def repC (L : Type) [Field L] [Algebra L F] (q : ℕ) [NeZero q] (ζ : (𝓞 F)ˣ) (h : ζ ^ q = 1) (χ : J → ZMod q) :
    Cq q →* GG L F J :=
  (diag L).comp (MonoidHom.pi fun j => chi q (toF ζ) (toF_pow h) (χ j).val)
def repD (L : Type) [Field L] [Algebra L F] (q : ℕ) [NeZero q] (ζ : (𝓞 F)ˣ) (h : ζ ^ q = 1) :
    Cq q × Cq q →* GG L F (ZMod q × ZMod q) :=
  (diag L).comp (MonoidHom.pi fun j => (chi q (toF ζ) (toF_pow h) j.1.val).coprod (chi q (toF ζ) (toF_pow h) j.2.val))
def BlockForm {X : Type} (g : GG L F J) (s : J → F ≃ₐ[L] F) (β : J → X)
    (g' : ∀ x : X, ({j // β j = x} → F) ≃ₗ[F] ({j // β j = x} → F)) : Prop :=
  ∀ w j, s j (g w j) = g' (β j) (fun i => s i.1 (w i.1)) ⟨j, rfl⟩
def ResF {k : Type} [Field k] (r : 𝓞 F →+* k) (x : F) (u : k) : Prop :=
  ∃ a b : 𝓞 F, r b ≠ 0 ∧ x * b = a ∧ r a = u * r b
def RedV (L : Type) [Field L] [Algebra L F] {k : Type} [Field k] (r : 𝓞 F →+* k) (x : J → F)
    (v : (F ≃ₐ[L] F) × J → k) : Prop := ∀ σ j, ResF r (σ (x j)) (v (σ, j))
def actO (σ : F ≃ₐ[L] F) : 𝓞 F ≃+* 𝓞 F := RingOfIntegers.mapRingEquiv σ.toRingEquiv
def Split (L : Type) [Field L] [NumberField L] [Algebra L F] {k : Type} [Field k] (r : 𝓞 F →+* k) : Prop :=
  (∀ v : (F ≃ₐ[L] F) → k, ∃ a : 𝓞 F, ∀ σ, r (actO σ a) = v σ) ∧
    ∀ a : 𝓞 F, (∀ σ : F ≃ₐ[L] F, r (actO σ a) = 0) →
      a ∈ (RingHom.ker (r.comp (algebraMap (𝓞 L) (𝓞 F)))).map (algebraMap (𝓞 L) (𝓞 F))
def IsMu {k : Type} [Field k] (r : 𝓞 F →+* k) (b : 𝓞 L)
    (μ : GLoc F J b →* (((F ≃ₐ[L] F) × J → k) ≃ₗ[k] ((F ≃ₐ[L] F) × J → k))) : Prop :=
  ∀ (g : GLoc F J b) x v, InLoc b x → RedV L r x v → RedV L r (g.1 x) (μ g v)
def IsBU (b : 𝓞 L) (α : Fˣ) : Prop :=
  ∀ P : HeightOneSpectrum (𝓞 F), algebraMap (𝓞 L) (𝓞 F) b ∉ P.asIdeal → ordP P α = 0
def pol (κ : ℤ) (M : ℕ) : ℤ[X] := ∏ j ∈ Finset.range M, (X - C (κ ^ j))
def polE (κ : ℤ) (M E : ℕ) : ℤ[X] := ∏ j ∈ (Finset.range M).erase E, (X - C (κ ^ j))
def polAct (γ : F ≃ₐ[L] F) (p : ℤ[X]) (α : Fˣ) : Fˣ :=
  ∏ i ∈ Finset.range (p.natDegree + 1), actU (γ⁻¹ ^ i) α ^ p.coeff i
def Carries (L : Type) [Field L] [Algebra L F] [Fintype J] (q : ℕ) (ζ : (𝓞 F)ˣ) (χ : J → ZMod q)
    (𝔟 : J → HeightOneSpectrum (𝓞 F) →₀ ℤ) (δ : ZMod q → Fˣ) (g : GG L F J) : Prop :=
  (∀ x, InLat 0 x ↔ InLat 𝔟 (g x)) ∧
    ∃ (s : J → F ≃ₐ[L] F) (β : J → ZMod q) (g' : ∀ x, ({j // β j = x} → F) ≃ₗ[F] ({j // β j = x} → F)),
      BlockForm g s β g' ∧ (∀ j, actU (s j) (toF ζ) ^ (χ j).val = toF ζ ^ (β j).val) ∧
        ∀ x, LinearEquiv.det (g' x) = δ x
end UpperTheory.V.ZK.Cl
end


