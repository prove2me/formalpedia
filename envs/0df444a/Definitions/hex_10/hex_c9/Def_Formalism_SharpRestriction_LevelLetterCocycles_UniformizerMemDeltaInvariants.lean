-- Prove2me | Definitions.hex_10.hex_c9.Def_Formalism_SharpRestriction_LevelLetterCocycles_UniformizerMemDeltaInvariants
-- name    : Formalism_SharpRestriction_LevelLetterCocycles_UniformizerMemDeltaInvariants
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-29T07:04:32.835143+00:00
-- url     : https://prove2.me/theorems/10c965d2-876b-5046-8de1-eb2e8ee058bc
-- title:
--   Uniformizer Mem Delta Invariants
-- statement:
--   Definitions and structural lemmas for Uniformizer Mem Delta Invariants, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/UniformizerMemDeltaInvariants.lean

import Mathlib
import Definitions.hex_25.hex_69.Def_Formalism_SharpRestriction_LevelLetterCocycles_LatticeBoundsOfThreeParts
import Definitions.hex_87.hex_19.Def_Formalism_SharpRestriction_LevelLetterCocycles_LengthNeTopOfSmul
import Definitions.hex_6a.hex_07.Def_Formalism_SharpRestriction_LevelLetterCocycles_QuotientImageDivisibility_LemmaDN0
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
namespace Formalism.MainNotions.RamifiedCoefficientChains.S9.LD
open Module Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.RamifiedCoefficientChains Formalism.MainNotions.RamifiedCoefficientChains.S9 Formalism.MainNotions.RamifiedCoefficientChains.S9.DCount
section Setup
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {PD : PeriodData G Qp K₀ K B BdR} {LL O : Type} [Field LL] [Algebra Qp LL] [TopologicalSpace LL]
    [CommRing O] [Algebra O LL] {v : AddValuation LL (WithTop ℚ)} {n : ℕ}
    (W : LocWach PD LL O v n) (T : LocLat G Qp LL O)
theorem ndl_smul (i : ZMod n) {a : LetA O n} (ha : a ∈ W.AΔ) {x : W.DD T} (hx : x ∈ NDl W T i) :
    a • x ∈ NDl W T i := by
  have hx' : x ∈ W.N T ∧ Formalism.MainNotions.CrystallineLiftingInputs.DL W T i x := hx
  have hD : (letE i : LetA O n) • x = x ∧ ∀ δ ∈ W.DelF, W.γD T δ x = x := hx'.2
  have ha' : ∀ δ ∈ W.DelF, W.γA δ a = a := ha
  show a • x ∈ W.N T ∧ Formalism.MainNotions.CrystallineLiftingInputs.DL W T i (a • x)
  refine ⟨(W.N T).smul_mem a hx'.1, ?_, ?_⟩
  · rw [smul_smul, mul_comm, ← smul_smul, hD.1]
  · intro δ hδ
    have hγ : letγ (W.γ₀ δ) a = a := ha' δ hδ
    rw [← algebraMap_smul W.EE a x, W.γD_smul, W.γE_ext, hD.2 δ hδ, hγ]
theorem phiPull_smul (i : ZMod n) {a : LetA O n} (ha : a ∈ W.AΔ) {x : W.DD T}
    (hx : x ∈ PhiPullΔ W T i) : a • x ∈ PhiPullΔ W T i := by
  have hle : PhiPullΔ W T i ≤
      (PhiPullΔ W T i).comap (a • (LinearMap.id : W.DD T →ₗ[O] W.DD T)) := by
    unfold PhiPullΔ
    rw [Submodule.span_le]
    rintro y ⟨c, hc, z, hz, rfl⟩
    refine Submodule.mem_comap.mpr ?_
    rw [LinearMap.smul_apply, LinearMap.id_apply, smul_smul]
    exact Submodule.subset_span ⟨a * c, mul_mem ha hc, z, hz, rfl⟩
  exact hle hx
theorem qp_mem (hπ : W.π₀ ∈ W.AΔ) : Formalism.MainNotions.LiftingTheory.qp W ∈ W.AΔ := by
  show W.π₀ + ((PD.p : ℕ) : LetA O n) ∈ W.AΔ
  exact add_mem hπ (Subalgebra.natCast_mem _ _)
def QhP (i : ZMod n) (h : ℕ) : Submodule O (W.DD T) :=
  (PhiPullΔ W T i).map ((Formalism.MainNotions.LiftingTheory.qp W ^ h) • (LinearMap.id : W.DD T →ₗ[O] W.DD T))
def Zh (i : ZMod n) (h : ℕ) : Submodule O ↥(NDl W T i) := (QhP W T i h).comap (NDl W T i).subtype
def qN (hπ : W.π₀ ∈ W.AΔ) (i : ZMod n) : ↥(NDl W T i) →ₗ[O] ↥(NDl W T i) :=
  (Formalism.MainNotions.LiftingTheory.qp W • (NDl W T i).subtype).codRestrict (NDl W T i)
    (fun x => ndl_smul W T i (qp_mem W hπ) x.2)
theorem qN_apply (hπ : W.π₀ ∈ W.AΔ) (i : ZMod n) (x : ↥(NDl W T i)) :
    ((qN W T hπ i x : ↥(NDl W T i)) : W.DD T) = Formalism.MainNotions.LiftingTheory.qp W • (x : W.DD T) := rfl
theorem zh_stable (hπ : W.π₀ ∈ W.AΔ) (i : ZMod n) (h : ℕ) :
    Zh W T i h ≤ (Zh W T i h).comap (qN W T hπ i) := by
  intro x hx
  have hx' : (x : W.DD T) ∈ (PhiPullΔ W T i).map
      ((Formalism.MainNotions.LiftingTheory.qp W ^ h) • (LinearMap.id : W.DD T →ₗ[O] W.DD T)) := hx
  obtain ⟨y, hy, hyx⟩ := Submodule.mem_map.mp hx'
  show ((qN W T hπ i x : ↥(NDl W T i)) : W.DD T) ∈ (PhiPullΔ W T i).map
      ((Formalism.MainNotions.LiftingTheory.qp W ^ h) • (LinearMap.id : W.DD T →ₗ[O] W.DD T))
  rw [qN_apply]
  refine Submodule.mem_map.mpr ⟨Formalism.MainNotions.LiftingTheory.qp W • y, phiPull_smul W T i (qp_mem W hπ) hy, ?_⟩
  rw [← hyx]
  simp only [LinearMap.smul_apply, LinearMap.id_apply]
  rw [smul_smul, smul_smul, mul_comm]
abbrev RR (i : ZMod n) (h : ℕ) := ↥(NDl W T i) ⧸ Zh W T i h
def qR (hπ : W.π₀ ∈ W.AΔ) (i : ZMod n) (h : ℕ) : Module.End O (RR W T i h) :=
  (Zh W T i h).mapQ (Zh W T i h) (qN W T hπ i) (zh_stable W T hπ i h)
def RRp (hπ : W.π₀ ∈ W.AΔ) (i : ZMod n) (h : ℕ) {m' : ℕ} (g : Fin m' → ↥(NDl W T i)) :
    Submodule O (RR W T i h) :=
  Submodule.span O {y | ∃ (a : ℕ) (j : Fin m'), y = (qR W T hπ i h ^ a) (Submodule.Quotient.mk (g j))}
theorem RRp_stable (hπ : W.π₀ ∈ W.AΔ) (i : ZMod n) (h : ℕ) {m' : ℕ} (g : Fin m' → ↥(NDl W T i)) :
    ∀ x ∈ RRp W T hπ i h g, qR W T hπ i h x ∈ RRp W T hπ i h g := by
  intro x hx
  have hle : RRp W T hπ i h g ≤ (RRp W T hπ i h g).comap (qR W T hπ i h) := by
    unfold RRp
    rw [Submodule.span_le]
    rintro y ⟨a, j, rfl⟩
    refine Submodule.mem_comap.mpr (Submodule.subset_span ⟨a + 1, j, ?_⟩)
    rw [pow_succ']
    rfl
  exact hle hx
end Setup
section Main
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {PD : PeriodData G Qp K₀ K B BdR} {LL O : Type} [Field LL] [Algebra Qp LL] [TopologicalSpace LL]
    [CommRing O] [Algebra O LL] {v : AddValuation LL (WithTop ℚ)} {n : ℕ}
    (W : LocWach PD LL O v n)
def DRData (T : LocLat G Qp LL O) (hπ : W.π₀ ∈ W.AΔ) (i : ZMod n) (h m c ρ : ℕ) : Prop :=
  ∃ (m' : ℕ) (_ : m' ≤ m) (g : Fin m' → ↥(NDl W T i)) (k : Fin m' → ℕ),
    Module.Free O (RR W T i h) ∧ Module.Finite O (RR W T i h) ∧ IsNilpotent (qR W T hπ i h) ∧
    (∃ e : ↥(RRp W T hπ i h g) ≃ₗ[O] ((j : Fin m') → Aq O (k j)),
      ∀ (x : ↥(RRp W T hπ i h g)) (j : Fin m'),
        e ⟨qR W T hπ i h x, RRp_stable W T hπ i h g x x.2⟩ j =
          Ideal.Quotient.mk _ PowerSeries.X * e x j) ∧
    (∀ (z : RR W T i h) (t : ℕ), ((PD.p : ℕ) : O) ^ t • z ∈ RRp W T hπ i h g →
      ((PD.p : ℕ) : O) ^ c • z ∈ RRp W T hπ i h g) ∧
    finrank O (RR W T i h ⧸ satL ((PD.p : ℕ) : O) (RRp W T hπ i h g)) ≤ ρ
def LemmaDN0' [NeZero n] : Prop :=
  ∀ (d : ℕ) (T₁ T₂ : LocLat G Qp LL O) (F : LatHom T₁.L T₂.L) (b : ZMod n → ℕ) (S η m : ℕ),
    SetCS W d T₁ T₂ F b S η m → m = 0 → ∀ i ∈ evens n d, ∀ x ∈ NDl W T₂ i,
      ((PD.p : ℕ) : O) ^ S • x ∈ (NDl W T₂ i).map (W.π₀ • (LinearMap.id : W.DD T₂ →ₗ[O] W.DD T₂)) ⊔
        (PhiPullΔ W T₂ i).map ((Formalism.MainNotions.LiftingTheory.qp W ^ (b i + S)) • (LinearMap.id : W.DD T₂ →ₗ[O] W.DD T₂))
def NinQbP [NeZero n] : Prop :=
  ∀ (d : ℕ) (T₁ T₂ : LocLat G Qp LL O) (F : LatHom T₁.L T₂.L) (b : ZMod n → ℕ) (S η m : ℕ),
    SetCS W d T₁ T₂ F b S η m → m = 0 → ∀ i ∈ evens n d, ∀ x ∈ NDl W T₂ i,
      x ∈ (PhiPullΔ W T₂ i).map ((Formalism.MainNotions.LiftingTheory.qp W ^ b i) • (LinearMap.id : W.DD T₂ →ₗ[O] W.DD T₂))
end Main
end Formalism.MainNotions.RamifiedCoefficientChains.S9.LD


