-- Prove2me | Definitions.hex_bc.hex_92.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsTotallyComplexExt
-- name    : Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsTotallyComplexExt
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-29T08:02:36.349374+00:00
-- url     : https://prove2.me/theorems/bc9220b3-ff8e-5163-80d8-e6cc33aa2da8
-- title:
--   Exists Totally Complex Ext
-- statement:
--   Definitions and structural lemmas for Exists Totally Complex Ext, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsTotallyComplexExt.lean

import Mathlib
import Definitions.hex_6d.hex_03.Def_Development_AutomorphicArithmetic_CyclotomicBounds_RamifiedDiscriminants_LogQdLeRd
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_aa.hex_37.Def_Development_AbelianVarietyTheory_Statements_CuspidalUnitaryTwists_ExistsSmallSpherical
import Definitions.hex_e2.hex_50.Def_Development_AbelianVarietyTheory_BlockTheory_TorsionBlocks_IntegralCoordinatesNorm
import Definitions.hex_2c.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_DefiniteThetaPairTermsNormsIndependentRepresenta
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb
import Theorems.hex_83.hex_aa.Thm_Formalism_FrobeniusOrbits_DiscrB_rdE
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam
import Theorems.hex_08.hex_e3.Thm_Formalism_PairingDivisionLocalBalance_GeV_mul
import Theorems.hex_a7.hex_05.Thm_GlobalTheory_ConjPoint_IsConj_mul
import Theorems.hex_5d.hex_fc.Thm_GlobalTheory_HasQExpansion_mul
import Theorems.hex_b5.hex_c8.Thm_GlobalTheory_Square_IsAwayUnit_mul
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Classical Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.TaylorLogMetric Formalism.MainNotions.StandardLatticesGL3 Formalism.L2.Indef.Tree.ArchimedeanLeafBounds.Cuts
open GlobalTheory.NormSum GlobalTheory.IndefiniteRowSideFullHecke.IntegralCoordinatesNorm
namespace GlobalTheory.NormSum.Compare
def ArchOne (G : D7 → ℕ → Prop) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ (D : D7) (cc : Ideal (𝓞 D.host.K)) (δ t0 : ℂ) (Q : ℕ), Crv D cc δ →
    GL3Theta.IsTwoTorsionPointUnkilled D (lamOf D cc δ) t0 → G D Q →
    ∀ (K : Type) [Field K] [NumberField K] [IsTotallyComplex K] (σ : K →+* ℂ) (ι : Type) (N : ℕ) (B L : ℝ)
      (P P' : ι → Pair D cc δ t0 Q) (zA zA' : ι → K),
      1 ≤ N → 1 ≤ B → 1 ≤ L → Real.log D.host.rdE ≤ L → |logDerivativeAtOne D| ≤ L →
      (∀ i, (P i).Small N B ∧ (P' i).Small N B) →
      (∀ i, σ (zA i) = ((P i).norm : ℂ) ∧ σ (zA' i) = ((P' i).norm : ℂ)) →
      ArchimedeanHeightBound zA zA' (bArch C (fF D) N B L Q)
def ArchAny (G : D7 → ℕ → Prop) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ (D : D7) (N : ℕ) (B L : ℝ) (Q : ℕ), 1 ≤ N ∧ 1 ≤ B ∧ G D Q ∧ Real.log D.host.rdE ≤ L →
    Real.log D.host.d ≤ L → |logDerivativeAtOne D| ≤ L →
    ∀ (K : Type) [Field K] [NumberField K] [IsTotallyComplex K] (emb : K →+* ℂ) (ι : Type) (zA zA' : ι → K),
      (∀ ij, IsNorm D Set.univ N B Q (emb (zA ij)) ∧ IsNorm D Set.univ N B Q (emb (zA' ij))) →
      ArchimedeanHeightBound zA zA' (bArch C (fF D) N B L Q)
def NormNeZero : Prop :=
  ∀ (D : D7) (δ t0 : ℂ) (Q : ℕ), GoodLevel D Q → ∀ P : Pair D ⊤ δ t0 Q, (∃ h T, P.coord h T ≠ 0) → P.norm ≠ 0
def IsNormAt (D : D7) (δ t0 : ℂ) (N : ℕ) (B : ℝ) (Q : ℕ) (x : ℂ) : Prop :=
  ∃ P : Pair D ⊤ δ t0 Q, P.Small N B ∧ x = (P.norm : ℂ)
def IntAt : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ (D : D7) (N : ℕ) (B L : ℝ) (Q : ℕ), Sizes D N B L Q → ∀ δ t0 : ℂ, Curve D ⊤ δ t0 →
    ∀ (K : Type) [Field K] [NumberField K] [IsTotallyComplex K] (emb : K →+* ℂ),
      ∃ dl : Formalism.PairingDivisionLocalBalance.Pl K → ℝ, ∀ (ι : Type) (zA zA' : ι → K),
        (∀ ij, IsNormAt D δ t0 N B Q (emb (zA ij)) ∧ IsNormAt D δ t0 N B Q (emb (zA' ij))) →
        (∀ ij, zA ij ≠ 0 ∧ zA' ij ≠ 0) → NonArchimedeanDefectBound dl zA zA' (bInt C (fF D) N B L Q)
section Places
open Formalism.DivisionValues (vw lw)
open Formalism.PairingDivisionLocalBalance (Pl)
open IsDedekindDomain
variable {K : Type} [Field K] [NumberField K]
end Places
def raise {D : D7} {cc : Ideal (𝓞 D.host.K)} {δ t0 : ℂ} {Q Q₁ : ℕ} (P : Pair D cc δ t0 Q) (hd : Q ∣ Q₁) (h0 : 0 < Q₁) :
    Pair D cc δ t0 Q₁ :=
  { P with
    pres := by
      obtain ⟨k, r, z, h1, h2, h3, h4⟩ := P.pres
      have hle : Q ≤ Q₁ := Nat.le_of_dvd h0 hd
      obtain ⟨m, rfl⟩ := hd
      refine ⟨k, r, z, fun i => ?_, fun i => ?_, fun ρ => (h3 ρ).trans ?_, h4⟩
      · rw [mul_comm, mul_smul]
        exact AddSubgroup.nsmul_mem _ (h1 i) m
      · have e : ((Q * m : ℕ) : Qbar) ^ (P.a * P.d) * r i =
            ((m ^ (P.a * P.d) : ℕ) : Qbar) * ((Q : Qbar) ^ (P.a * P.d) * r i) := by
          push_cast; ring
        rw [e]
        exact (isIntegral_natCast _).mul (h2 i)
      · exact pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast hle) _
    idx_le := P.idx_le.trans (Nat.pow_le_pow_left (Nat.le_of_dvd h0 hd) _) }
def CoordClauses {D : D7} {cc : Ideal (𝓞 D.host.K)} {δ t0 : ℂ} {Q : ℕ} (P : Pair D cc δ t0 Q) (l : ℕ) [Fact l.Prime]
    (e_vp : ℝ) : Prop :=
  (∀ h : GA D P.d, ∃ γ ∈ ratG D P.d, ∃ j ∈ P.J, IntOver D l (γ * h * j)) ∧
    (∀ h : GA D P.d, gam D P.J h ≠ 0 ∧ (padicValNat l (gam D P.J h) : ℝ) ≤ e_vp) ∧
    ∀ h : GA D P.d, IntOver D l h → ∀ T, ∃ hz : P.coord h T ∈ Qbar,
      ∀ lam : Qbar →+* ℂ_[l], ‖lam ⟨P.coord h T, hz⟩‖ ≤ (l : ℝ) ^ e_vp
def CoordsLev (D : D7) (G : ℕ → Prop) (N : ℕ) (B : ℝ) (Q : ℕ) (del_vp : ℕ → ℝ) : Prop :=
  ∀ (δ t0 : ℂ) (l : ℕ) [Fact l.Prime] (Q' : ℕ), G Q' → Nat.Coprime Q' l → ∀ P : Pair D ⊤ δ t0 (Q * Q'), P.Small N B →
    CoordClauses P l (del_vp l)
def NormNeZeroAt (D : D7) (N : ℕ) (B : ℝ) (Q : ℕ) : Prop :=
  ∀ (δ t0 : ℂ) (P : Pair D ⊤ δ t0 Q), P.Small N B → (∃ h T, P.coord h T ≠ 0) → P.norm ≠ 0
def IntLev (G : D7 → ℕ → Prop) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ (D : D7) (N : ℕ) (B L : ℝ) (Q : ℕ), Sizes D N B L Q →
    ∃ (S : Finset ℕ) (del_vp : ℕ → ℝ), Del S del_vp (bInt C (fF D) N B L Q) ∧
      CoordsLev D (G D) N B Q del_vp ∧ NormsInt D {⊤} N B Q S del_vp (bInt C (fF D) N B L Q)
def CoordOnly (G : D7 → ℕ → Prop) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ (D : D7) (N : ℕ) (B L : ℝ) (Q : ℕ), Sizes D N B L Q →
    ∃ (S : Finset ℕ) (del_vp : ℕ → ℝ), Del S del_vp (bInt C (fF D) N B L Q) ∧ CoordsLev D (G D) N B Q del_vp
end GlobalTheory.NormSum.Compare


