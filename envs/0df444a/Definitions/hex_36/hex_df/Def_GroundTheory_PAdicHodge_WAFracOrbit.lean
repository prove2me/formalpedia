-- Prove2me | Definitions.hex_36.hex_df.Def_GroundTheory_PAdicHodge_WAFracOrbit
-- name    : GroundTheory_PAdicHodge_WAFracOrbit
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-19T00:02:52.50428+00:00
-- url     : https://prove2.me/theorems/36df7367-20d7-59ea-b62c-b187d7ecc6f5
-- title:
--   WAFrac Orbit
-- statement:
--   Definitions and structural lemmas for WAFrac Orbit, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/WAFracOrbit.lean

import Mathlib
import Definitions.hex_ac.hex_4f.Def_GroundTheory_PAdicHodge_WAPeriodT
import Definitions.hex_95.hex_c1.Def_GroundTheory_PAdicHodge_WABridgeGerm
import Definitions.hex_72.hex_a3.Def_GroundTheory_PAdicHodge_CauchySeqOfIncrements
import Definitions.hex_42.hex_b9.Def_GroundTheory_PAdicHodge_ExtRobbaTrivialV
import Theorems.hex_6e.hex_85.Thm_GroundTheory_PAdicHodge_DMTeich_IsInt_frob
import Theorems.hex_82.hex_c4.Thm_GroundTheory_PAdicHodge_DMTeich_IsInt_pow_mul
import Theorems.hex_41.hex_52.Thm_GroundTheory_PAdicHodge_TeichLift_Econ_le_Edag
import Theorems.hex_a8.hex_35.Thm_GroundTheory_PAdicHodge_TeichLift_TeichFrob_pow_succ
import Theorems.hex_32.hex_08.Thm_GroundTheory_PAdicHodge_TeichLift_TeichFrob_pow_zero
import Theorems.hex_08.hex_53.Thm_GroundTheory_PAdicHodge_TeichLift_TeichFrob_tendsto_radSeq
import Theorems.hex_5f.hex_1f.Thm_GroundTheory_PAdicHodge_WittTilt_coeff_frob
import Theorems.hex_1a.hex_e8.Thm_GroundTheory_PAdicHodge_WittTilt_galIso_mem_int

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
namespace GroundTheory.PAdicHodge
namespace TeichLift
variable {p : ℕ} [hp : Fact p.Prime] {L : Type*} [NontriviallyNormedField L] [IsUltrametricDist L]
  [CharP L p] [PerfectRing L p] {Γ : Type*} [CommRing Γ] (T : TeichLift p L Γ)
end TeichLift
namespace WAFrac
open _root_.WittVector WittTilt PhiGamma TeichLift UniformSpace WAEval WAPeriodT WABridge Filter
  Topology
variable {p : ℕ} [hp : Fact p.Prime]
local notation "𝓣" => teichLift ℂ_[p] p
local notation "𝒪♭" => PreTilt (normInteger ℂ_[p]) p
theorem isPrimOne_frob {ξ : (𝓣).int} (hξ : (𝓣).IsPrimOne ξ) :
    (𝓣).IsPrimOne ⟨(frob ℂ_[p] p).φ ξ, (frob ℂ_[p] p).map_int _ ξ.2⟩ where
  coeff_zero_ne := by
    show (𝓣).coeff ((frob ℂ_[p] p).φ ξ) 0 ≠ 0
    rw [coeff_frob]; exact pow_ne_zero _ hξ.coeff_zero_ne
  norm_coeff_zero_lt := by
    show ‖(𝓣).coeff ((frob ℂ_[p] p).φ ξ) 0‖ < 1
    rw [coeff_frob, norm_pow]; exact pow_lt_one₀ (norm_nonneg _) hξ.norm_coeff_zero_lt hp.out.ne_zero
  norm_coeff_one := by
    show ‖(𝓣).coeff ((frob ℂ_[p] p).φ ξ) 1‖ = 1
    rw [coeff_frob, norm_pow, hξ.norm_coeff_one, one_pow]
def frobPt (P : (𝓣).Pt) : (𝓣).Pt :=
  ⟨⟨(frob ℂ_[p] p).φ P.1, (frob ℂ_[p] p).map_int _ P.1.2⟩, isPrimOne_frob P.2⟩
theorem ptRad_frobPt (P : (𝓣).Pt) : (𝓣).ptRad (frobPt P).1 = (𝓣).ptRad P.1 ^ p := by
  show ‖(𝓣).coeff ((frob ℂ_[p] p).φ P.1) 0‖ = ‖(𝓣).coeff (P.1 : WC p) 0‖ ^ p
  rw [coeff_frob, norm_pow]
variable {K : IntermediateField ℚ_[p] (PadicAlgCl p)}
theorem isPrimOne_gal (σ : Gal(PadicAlgCl p/K)) {ξ : (𝓣).int} (hξ : (𝓣).IsPrimOne ξ) :
    (𝓣).IsPrimOne ⟨(galIso σ).ψ ξ, galIso_mem_int σ ξ.2⟩ where
  coeff_zero_ne := by
    show (𝓣).coeff ((galIso σ).ψ ξ) 0 ≠ 0
    rw [(galIso σ).coeff_map]
    exact fun h => hξ.coeff_zero_ne ((galIso σ).g.injective (h.trans (map_zero _).symm))
  norm_coeff_zero_lt := by
    show ‖(𝓣).coeff ((galIso σ).ψ ξ) 0‖ < 1
    rw [(galIso σ).coeff_map, (galIso σ).norm_g]; exact hξ.norm_coeff_zero_lt
  norm_coeff_one := by
    show ‖(𝓣).coeff ((galIso σ).ψ ξ) 1‖ = 1
    rw [(galIso σ).coeff_map, (galIso σ).norm_g]; exact hξ.norm_coeff_one
def galPt (σ : Gal(PadicAlgCl p/K)) (P : (𝓣).Pt) : (𝓣).Pt :=
  ⟨⟨(galIso σ).ψ P.1, galIso_mem_int σ P.1.2⟩, isPrimOne_gal σ P.2⟩
end WAFrac
namespace TeichLift
variable {p : ℕ} [hp : Fact p.Prime] {L : Type*} [NontriviallyNormedField L] [IsUltrametricDist L]
  [CharP L p] [PerfectRing L p] {Γ : Type*} [CommRing Γ] {T : TeichLift p L Γ}
open Filter Topology
end TeichLift
namespace WAFrac
open _root_.WittVector WittTilt PhiGamma TeichLift UniformSpace WAEval WAPeriodT WABridge Filter
  Topology
variable {p : ℕ} [hp : Fact p.Prime]
local notation "𝓣" => teichLift ℂ_[p] p
local notation "𝒪♭" => PreTilt (normInteger ℂ_[p]) p
section Prod
def ptInf (Q : ℕ → (𝓣).Pt) (s : ℕ → ℝ) (hs0 : ∀ n, 0 ≤ s n) (hs : Tendsto s atTop (𝓝 0))
    (hQ : ∀ n, (𝓣).ptRad (Q n).1 ≤ s n) (ρ0 : Set.Ioo (0 : ℝ) 1) : (𝓣).InfProd ρ0 :=
  InfProd.ofLists (𝓣) ρ0 (fun n => [Q n]) s hs0 hs (fun n P hP => by
    rw [List.mem_singleton] at hP; rw [hP]; exact hQ n)
end Prod
def ptSeq (P0 : (𝓣).Pt) (n : ℕ) : (𝓣).Pt := frobPt^[n] P0
theorem ptSeq_zero (P0 : (𝓣).Pt) : ptSeq P0 0 = P0 := rfl
theorem ptSeq_succ (P0 : (𝓣).Pt) (n : ℕ) : ptSeq P0 (n + 1) = frobPt (ptSeq P0 n) :=
  Function.iterate_succ_apply' _ _ _
theorem ptRad_ptSeq (P0 : (𝓣).Pt) (n : ℕ) :
    (𝓣).ptRad (ptSeq P0 n).1 = (𝓣).ptRad P0.1 ^ p ^ n := by
  induction n with
  | zero => rw [ptSeq_zero, pow_zero, pow_one]
  | succ n ih => rw [ptSeq_succ, ptRad_frobPt, ih, ← pow_mul, pow_succ]
def radSeq (P0 : (𝓣).Pt) (n : ℕ) : ℝ := (𝓣).ptRad P0.1 ^ p ^ n
theorem radSeq_nonneg (P0 : (𝓣).Pt) (n : ℕ) : 0 ≤ radSeq P0 n :=
  pow_nonneg ((𝓣).ptRad_pos' P0.2).le _
theorem tendsto_radSeq (P0 : (𝓣).Pt) : Tendsto (radSeq P0) atTop (𝓝 0) := by
  have h0 := ((𝓣).ptRad_pos' P0.2).le
  have h1 := (𝓣).ptRad_lt_one' P0.2
  refine squeeze_zero (radSeq_nonneg P0) (fun n => ?_) (tendsto_pow_atTop_nhds_zero_of_lt_one h0 h1)
  exact pow_le_pow_of_le_one h0 h1.le (Nat.lt_pow_self hp.out.one_lt).le
def fInf (P0 : (𝓣).Pt) (ρ0 : Set.Ioo (0 : ℝ) 1) : (𝓣).InfProd ρ0 :=
  ptInf (ptSeq P0) (radSeq P0) (radSeq_nonneg P0) (tendsto_radSeq P0)
    (fun n => (ptRad_ptSeq P0 n).le) ρ0
section Galois
variable {K : IntermediateField ℚ_[p] (PadicAlgCl p)}
theorem ptRad_galPt (σ : Gal(PadicAlgCl p/K)) (P : (𝓣).Pt) :
    (𝓣).ptRad (galPt σ P).1 = (𝓣).ptRad P.1 := by
  show ‖(𝓣).coeff ((galIso σ).ψ P.1) 0‖ = ‖(𝓣).coeff (P.1 : WC p) 0‖
  rw [(galIso σ).coeff_map, (galIso σ).norm_g]
def fInfGal (σ : Gal(PadicAlgCl p/K)) (P0 : (𝓣).Pt) (ρ0 : Set.Ioo (0 : ℝ) 1) : (𝓣).InfProd ρ0 :=
  ptInf (fun n => galPt σ (ptSeq P0 n)) (radSeq P0) (radSeq_nonneg P0) (tendsto_radSeq P0)
    (fun n => by rw [ptRad_galPt]; exact (ptRad_ptSeq P0 n).le) ρ0
end Galois
theorem normPt_mem_Edag (P : (𝓣).Pt) : (𝓣).normPt P.2 ∈ (𝓣).Edag :=
  (𝓣).Econ_le_Edag (rhoMid p) ((𝓣).normPt_mem_Econ P.2 _)
def normPtE (P : (𝓣).Pt) : (𝓣).Edag := ⟨_, normPt_mem_Edag P⟩
def fTilde (P0 : (𝓣).Pt) : (𝓣).RobbaTilde := (𝓣).ofRad (rhoMid p) (fInf P0 (rhoMid p)).prod
variable {ε : PreTilt (normInteger ℂ_[p]) p} (hε : PreTilt.untilt ε = 1)
  (hζ : PreTilt.untilt ((_root_.frobeniusEquiv (PreTilt (normInteger ℂ_[p]) p) p).symm ε) ≠ 1)
end WAFrac
end GroundTheory.PAdicHodge


