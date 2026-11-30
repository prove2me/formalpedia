-- Prove2me | Definitions.hex_1e.hex_0e.Def_GroundTheory_HeightsAndTheta_Heights_StabilizerCovolume_HtBoundary
-- name    : GroundTheory_HeightsAndTheta_Heights_StabilizerCovolume_HtBoundary
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-29T13:17:40.159658+00:00
-- url     : https://prove2.me/theorems/1e0ea776-79d4-5fec-b5f8-85b959108066
-- title:
--   Ht Boundary
-- statement:
--   Definitions and structural lemmas for Ht Boundary, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/StabilizerCovolume/HtBoundary.lean

import Mathlib
import Definitions.hex_68.hex_d3.Def_GroundTheory_HeightsAndTheta_Heights_StabilizerCovolume_Objects
import Definitions.hex_96.hex_92.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_FlagIndices
import Theorems.hex_18.hex_12.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_ext
import Theorems.hex_31.hex_a8.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_add
import Theorems.hex_44.hex_64.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_mkSection
import Theorems.hex_91.hex_33.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_neg
import Theorems.hex_13.hex_f9.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_sub
import Theorems.hex_69.hex_95.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_zero
import Theorems.hex_b1.hex_db.Thm_P2M_GroundTheory_Heights__Heights_CP_liftCLM_apply_9967eb0e0ab3
import Theorems.hex_c8.hex_1a.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_one_661faae583ac
import Theorems.hex_51.hex_30.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_zero_4f3b615e7508
import Theorems.hex_17.hex_ed.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_Line_phMu_line_520237ac3205
import Theorems.hex_86.hex_21.Thm_P2M_GroundTheory_Heights__Heights_Regular_ProjectiveLine_cpCutoff_a04a19ea4f96
import Theorems.hex_d9.hex_5f.Thm_ReciprocityTheory_AnForm_A_mollifierInhabit_thm
import Theorems.hex_46.hex_2d.Thm_ReciprocityTheory_AnForm_M_ima_apply
import Theorems.hex_6b.hex_e7.Thm_ReciprocityTheory_AnForm_M_rea_apply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_add
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_mkSection
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_neg
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_sub
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_zero
attribute [local simp] P2M_GroundTheory_Heights__Heights_CP_liftCLM_apply_9967eb0e0ab3
attribute [local simp] P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_one_661faae583ac
attribute [local simp] P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_zero_4f3b615e7508
attribute [local simp] ReciprocityTheory.AnForm.M.ima_apply
attribute [local simp] ReciprocityTheory.AnForm.M.rea_apply


set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
namespace GroundTheory.Heights₂.Heights.NineStatements
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo NumberField GroundTheory.Heights₂.Heights.LowerBoundFree Filter Topology
namespace HtBoundary
section Objects
variable {II : IntersectionSystem} {Ψ : Type} [Fintype Ψ] {K : Type} [Fintype K] {ι : K → Type}
  [∀ k, Fintype (ι k)] {Ω : Type} [Field Ω] [Algebra ℚ Ω] {E : Ψ → Type} [∀ τ, AddCommGroup (E τ)]
  [∀ τ, Module Ω (E τ)] {Em : Type} [Field Em] [NumberField Em] [IsCMField Em]
def cuspWt (D : FullerData II Ψ K ι Ω E Em) (z : (Σ k, ι k) → ℂ) : ℝ :=
  phMu D.mu z + D.cuspU z / 2
variable (Em) in

def logDerivL : ℝ :=
  limUnder (𝓝[>] (1 : ℝ)) fun σ : ℝ =>
    (logDeriv (dedekindZeta Em) σ - logDeriv (dedekindZeta (maximalRealSubfield Em)) σ).re
variable (Em) in

def La (B : ℕ) : ℝ := Real.log (B * rootDiscr Em) + |logDerivL Em|
def Holds (Ch : ℝ) (D : FullerData II Ψ K ι Ω E Em) {M : XModel D.toComponentData}
    (S : BoundedRegularisationSetting M D.Xo D.mu.aMu (cuspWt D)) : Prop :=
  ∀ B p q : ℕ, 4 * D.f * D.N ^ 2 ≤ B → 1 ≤ p → p ≤ q → ∀ t' : ℝ, 0 < t' → t' ≤ 1 →
    ∀ W : Ideal (MRing ι), IsArithVar W 1 → mCoordIdeal D.y ≤ W → ¬ OffBoundary D.Bd W →
      -(Ch * D.f * D.j' * La Em B) - (p : ℝ) / q * D.KA ≤ htMUc D.mu S B p q t' W
end Objects
def Statement : Prop :=
  ∃ Ch : ℝ, ∀ (II : IntersectionSystem), IsIntersectionSystem II →
    ∀ (Ψ : Type) [Fintype Ψ] (K : Type) [Fintype K] (ι : K → Type) [∀ k, Fintype (ι k)]
      (Ω : Type) [Field Ω] [Algebra ℚ Ω] (E : Ψ → Type) [∀ τ, AddCommGroup (E τ)] [∀ τ, Module Ω (E τ)]
      (Em : Type) [Field Em] [NumberField Em] [IsCMField Em]
      (D : FullerData II Ψ K ι Ω E Em) (M : XModel D.toComponentData)
      (S : BoundedRegularisationSetting M D.Xo D.mu.aMu (cuspWt D)), S.IsTied → Holds Ch D S
namespace Flat
open GroundTheory.Heights₂.Heights.LowerBoundFree.Line GroundTheory.Heights₂.Heights.Regular.ProjectiveLine
variable (II : IntersectionSystem)
  (hII : ∀ W : Ideal (MRing (PBlk 2)), IsArithVar W 1 → 0 ≤ II Unit (PBlk 2) W 1 ![fsLine 2])
theorem lineF_eq : lineF = (lineDataHodge II hII).F () := by
  show Submodule.span Ω {Pi.single 0 1} = Submodule.span Ω ((Pi.basisFun Ω (Fin 2)) '' {i | (i : ℕ) < 1})
  congr 1
  ext v
  simp only [Set.mem_image, Set.mem_ofPred_eq, Set.mem_singleton_iff]
  constructor
  · rintro rfl
    exact ⟨0, by simp, by simp⟩
  · rintro ⟨i, hi, rfl⟩
    rw [show i = 0 from Fin.ext (Nat.lt_one_iff.mp hi)]
    simp
def flatFuller : FullerData II Unit Unit (PBlk 2) Ω (fun _ => Fin 2 → Ω) Gauss.Em where
  toComponentDataHodge := lineDataHodge II hII
  herm := Gauss.gaussDatum
  per _ _ := 1
  per_witt _ _ _ := Gauss.gauss_signature
  per_torus _ _ _ := rfl
  nStrata := 0
  stratum := Fin.elim0
  stratum_sub s := s.elim0
  stratum_cover _ h := absurd h (Set.notMem_empty _)
  stratum_torus s := s.elim0
  torLat := Fin.elim0
  torLat_le s := s.elim0
  torLat_ne s := s.elim0
  torLat_iso s := s.elim0
  torLat_sat s := s.elim0
  nz_near s := s.elim0
  mu := lineHodge II hII
  mu_F _ := lineF_eq II hII
  htLat _ _ := (lineData II hII).W ()
  ht_away _ h := absurd h (Finset.notMem_empty _)
theorem flatFuller_cuspU (z : (Σ _ : Unit, Fin 2) → ℂ) : (flatFuller II hII).cuspU z = 0 := by
  simp [FullerData.cuspU, flatFuller, Real.iSup_of_isEmpty]
def flatBReg : BoundedRegularisationSetting lineModel (flatFuller II hII).Xo (flatFuller II hII).mu.aMu
    (cuspWt (flatFuller II hII)) where
  ref := refOne
  ref_deg := rfl
  ref_smooth := refOne_smooth
  B := cpBounded
  th_ref x y _ := th_ref_line x y
  ph_eq z hz := by
    have h0 : phMu (flatFuller II hII).mu z = 0 := phMu_line (II := II) (hII := hII) (mem_mcPts_line.1 hz.2)
    show (0 : ℝ) = _
    rw [cuspWt, flatFuller_cuspU, h0, refOne_h, Real.log_one]
    ring
  ρ := (ReciprocityTheory.AnForm.A.mollifierInhabit_thm 1).some
  η := cpEta
  Cη := cpCutoff.choose
  cutoff := cpCutoff.choose_spec
  e1 t := t
  e1_ge _ _ := le_rfl
end Flat
end HtBoundary
end GroundTheory.Heights₂.Heights.NineStatements


