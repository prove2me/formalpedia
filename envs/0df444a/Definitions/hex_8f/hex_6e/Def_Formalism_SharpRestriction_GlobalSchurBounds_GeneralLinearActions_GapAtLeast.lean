-- Prove2me | Definitions.hex_8f.hex_6e.Def_Formalism_SharpRestriction_GlobalSchurBounds_GeneralLinearActions_GapAtLeast
-- name    : Formalism_SharpRestriction_GlobalSchurBounds_GeneralLinearActions_GapAtLeast
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-28T04:08:49.810742+00:00
-- url     : https://prove2.me/theorems/8f6e3bb9-f29d-48d8-8166-af0bbc4f3b49
-- title:
--   Gap At Least
-- statement:
--   Definitions and structural lemmas for Gap At Least, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GlobalSchurBounds/GeneralLinearActions/GapAtLeast.lean

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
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
namespace Formalism.MainNotions.StandardLattice
open NumberField Formalism.BasicNotions Finset
def stdForm (K : Type) [Field K] [StarRing K] (M : ℕ) : (Fin M → K) →ₗ⋆[K] (Fin M → K) →ₗ[K] K :=
  LinearMap.mk₂'ₛₗ (starRingEnd K) (RingHom.id K) (fun x y => ∑ i, star (x i) * y i)
    (by intro x x' y; simp [add_mul, Finset.sum_add_distrib])
    (by intro c x y; simp [Finset.mul_sum, mul_assoc, starRingEnd_apply])
    (by intro x y y'; simp [mul_add, Finset.sum_add_distrib])
    (by intro c x y; simp [Finset.mul_sum]; exact Finset.sum_congr rfl (fun i _ => by ring))
def stdLat (K : Type) [Field K] [NumberField K] (M : ℕ) : Submodule (𝓞 K) (Fin M → K) :=
  Submodule.span (𝓞 K) (Set.range (fun i : Fin M => (Pi.single i 1 : Fin M → K)))
def massI (D : D7) (M : ℕ) : ℝ :=
  letI := D.host.cmStar
  Formalism.HermitianLatticesTheory.mass (stdForm D.host.E M) (stdLat D.host.E M)
def zetaR (M : ℕ) : ℝ := ∑' n : ℕ, 1 / ((n : ℝ) + 1) ^ M
def vand {N : ℕ} (x : Fin N → ℝ) : ℝ := ∏ a : Fin N, ∏ b ∈ univ.filter (fun b => a < b), (x a - x b)
def facProd (N : ℕ) : ℝ := ∏ i ∈ range N, ((i.factorial : ℕ) : ℝ)
def dimV {N : ℕ} (x : Fin N → ℝ) : ℝ := vand x / facProd N
def rhoN {N : ℕ} (s : Fin N → Bool) (c : Fin N) : ℝ :=
  (((univ.filter (fun b => c < b ∧ s b ≠ s c)).card : ℝ) -
    ((univ.filter (fun a => a < c ∧ s a ≠ s c)).card : ℝ)) / 2
def nPlus {N : ℕ} (s : Fin N → Bool) : ℕ := (univ.filter (fun a => s a = true)).card
def nMinus {N : ℕ} (s : Fin N → Bool) : ℕ := (univ.filter (fun a => s a = false)).card
def dTau {N : ℕ} (s : Fin N → Bool) (lam : Fin N → ℝ) : ℝ :=
  (∏ a : Fin N, ∏ b ∈ univ.filter (fun b => a < b ∧ s a = s b),
      ((lam a + rhoN s a) - (lam b + rhoN s b))) /
    (facProd (nPlus s) * facProd (nMinus s))
def lamAbs {N : ℕ} (lam : Fin N → ℝ) : ℝ := ⨆ a : Fin N, ⨆ b : Fin N, |lam a - lam b|
def GapAtLeast {N : ℕ} (s : Fin N → Bool) (lam : Fin N → ℝ) (h : ℝ) : Prop :=
  ∀ a b : Fin N, s a ≠ s b → h ≤ |lam a - lam b|
def rowLam (D : D7) (ρ : D.what₂.Tau) : Fin (D.R.k - 1 + D.R.m) → ℝ :=
  Fin.append (fun i => (((D.hc ρ).v i : ℚ) : ℝ)) (fun j => -(((D.hc ρ).b j : ℚ) : ℝ))
def rowSgn (D : D7) : Fin (D.R.k - 1 + D.R.m) → Bool :=
  Fin.append (fun _ => true) (fun j : Fin D.R.m => decide (j.val % 2 = 0))
def IsUnitri {n : ℕ} {F : Type} [Zero F] [One F] (A : Matrix (Fin n) (Fin n) F) : Prop :=
  (∀ i j, j < i → A i j = 0) ∧ ∀ i, A i i = 1
def blk (rS k i : ℕ) : ℕ := if i < rS then i else if i < rS + k + 1 then rS else i - k
def IsRowLev (k rS : ℕ) {n : ℕ} {F : Type} [Zero F] [One F] (A : Matrix (Fin n) (Fin n) F) : Prop :=
  (∀ i j : Fin n, blk rS k j.val < blk rS k i.val → A i j = 0) ∧ (∀ i, A i i = 1) ∧
  (∀ i j : Fin n, blk rS k i.val = blk rS k j.val → j < i → A i j = 0) ∧
  (∀ i j : Fin n, j.val = rS + k → i ≠ j → blk rS k i.val = rS → A i j = 0)
def idxLoc (F : Type) [CommRing F] (n : ℕ) (P : Matrix (Fin n) (Fin n) F → Prop) : ℝ :=
  (Nat.card (GL (Fin n) F) : ℝ) / (Nat.card {A : GL (Fin n) F // P (A : Matrix (Fin n) (Fin n) F)} : ℝ)
def idxColLoc (g k : ℕ) : ℝ := idxLoc (ZMod g) k IsUnitri
def idxRowLoc (g k m : ℕ) : ℝ := idxLoc (ZMod g) (k + m - 1) (IsRowLev k (m / 2 - 1))
def idxPi (D : D7) (g₁ g₂ : ℕ) : ℝ := idxColLoc g₁ D.R.k ^ D.R.f * idxColLoc g₂ D.R.k ^ D.R.f
def idxSig (D : D7) (g₁ g₂ : ℕ) : ℝ :=
  idxRowLoc g₁ D.R.k D.R.m ^ D.R.f * idxRowLoc g₂ D.R.k D.R.m ^ D.R.f
def dimN (k m : ℕ) : ℕ :=
  ((range (k + m - 1) ×ˢ range (k + m - 1)).filter
    (fun p : ℕ × ℕ => p.1 < p.2 ∧ blk (m / 2 - 1) k p.1 ≠ blk (m / 2 - 1) k p.2)).card
def duStarP (D : D7) (g₁ g₂ : ℕ) (uc : D.what₂.Tau → Fin D.R.k → ℝ) : ℝ :=
  massI D D.R.k * idxPi D g₁ g₂ * ∏ ρ, dimV (uc ρ)
def DstarP (D : D7) (g₁ g₂ : ℕ) (volY0 : ℝ) (dsig : D.what₂.Tau → ℝ) : ℝ :=
  volY0 * idxSig D g₁ g₂ * ∏ ρ, dsig ρ
def logXu (D : D7) (Dst dst : ℝ) : ℝ := (1 / ((D.R.f : ℝ) * D.R.k)) * Real.log (Dst / dst)
def volY0 (D : D7) : ℝ := letI := D.host.cmStar; D.vol (D.sp.Y 0)
def uColR (D : D7) (u : D.what₂.Word) (ρ : D.what₂.Tau) : Fin D.R.k → ℝ :=
  fun i => (((D.hcW u ρ).u i : ℚ) : ℝ)
def duStarU (D : D7) (u : D.what₂.Word) : ℝ := duStarP D (D.host.g 0) (D.host.g 1) (uColR D u)
def DstarD (D : D7) : ℝ := DstarP D (D.host.g 0) (D.host.g 1) (volY0 D) D.dsig
def logXuD (D : D7) (u : D.what₂.Word) : ℝ := logXu D (DstarD D) (duStarU D u)
end Formalism.MainNotions.StandardLattice


