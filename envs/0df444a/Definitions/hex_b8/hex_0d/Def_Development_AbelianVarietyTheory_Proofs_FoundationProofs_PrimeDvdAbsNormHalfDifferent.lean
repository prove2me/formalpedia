-- Prove2me | Definitions.hex_b8.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_PrimeDvdAbsNormHalfDifferent
-- name    : Development_AbelianVarietyTheory_Proofs_FoundationProofs_PrimeDvdAbsNormHalfDifferent
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-03T12:35:13.521061+00:00
-- url     : https://prove2.me/theorems/b80d4067-2127-5145-8dc6-308df2308410
-- title:
--   Prime Dvd Abs Norm Half Different
-- statement:
--   Definitions and structural lemmas for Prime Dvd Abs Norm Half Different, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/PrimeDvdAbsNormHalfDifferent.lean

import Mathlib
import Definitions.hex_cb.hex_43.Def_Development_AutomorphicArithmetic_CyclotomicBounds_RamifiedDiscriminants_HalfNorm
import Definitions.hex_ca.hex_7c.Def_Development_AbelianVarietyTheory_BlockTheory_TorsionBlocks_TwistCoverDesign
import Definitions.hex_5b.hex_c9.Def_Formalism_LocalToGlobal_IndefiniteReal_OneMapT
import Definitions.hex_04.hex_e9.Def_Formalism_FrobeniusOrbits_FrobeniusOrbitsProofs_DiscrB
import Definitions.hex_02.hex_13.Def_Formalism_FrobeniusOrbits_FrobeniusOrbitsProofs_DiscriminantRealSubfield
import Definitions.hex_bb.hex_ed.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_HolomorphicFamilies_ModelLatIn
import Definitions.hex_6c.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IdealPeriodLatticeOfCurveDatum
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_70.hex_69.Thm_Formalism_IndefR_FWT_IsChosenExtremalVector_norm
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_f5.hex_07.Thm_Formalism_L2_Pj_MuVal_norm
import Theorems.hex_83.hex_3e.Thm_Formalism_MainNotions_G_IsCs_three_le
import Theorems.hex_a1.hex_e4.Thm_ReciprocityTheory_Gal_LocalEulerCharAt_restrict
import Theorems.hex_5c.hex_0c.Thm_ReciprocityTheory_Gal_LocalEulerChar_restrict
import Theorems.hex_a4.hex_3e.Thm_ReciprocityTheory_Gal_LocalFinitenessAt_restrict
import Theorems.hex_0f.hex_e4.Thm_ReciprocityTheory_Gal_LocalFiniteness_restrict
import Theorems.hex_90.hex_48.Thm_ReciprocityTheory_Gal_LocalTateDualityAt_restrict
import Theorems.hex_e9.hex_4c.Thm_ReciprocityTheory_Gal_LocalTateDuality_restrict
import Theorems.hex_5d.hex_e8.Thm_ReciprocityTheory_Gal_UnramifiedOrthogonalityAt_restrict
import Theorems.hex_16.hex_c8.Thm_ReciprocityTheory_Gal_UnramifiedOrthogonality_restrict

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.HalfCompare
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.L2.Pj Formalism.L2.Indef Formalism.IndefR.Links Formalism.IndefR.FWT GlobalTheory.IndefiniteRowSideFullHecke.TwistCoverDesign
open ReciprocityTheory.ChartRestriction.G.Geo.Tor (Level Coeff Moduli)
variable {D : D7}
abbrev badInt (D : D7) : ℕ := D.host.QS * D.host.q * Ideal.absNorm D.host.ccK
section Lev
variable {H : ModHost D}
def LevelClauses (l : Level H) (pd : ℕ) (I : Ideal (𝓞 D.host.E)) (l₂ : Level H) : Prop :=
  l.Dvd l₂ ∧ l₂.M = l.M * pd ∧ Nat.Coprime pd l.M ∧ l₂.Mb = l.Mb * I ∧
    I ⊔ I.map (H.bar : 𝓞 D.host.E →+* 𝓞 D.host.E) = ⊤
theorem LevelClauses.norm {l l₂ : Level H} {pd : ℕ} {I : Ideal (𝓞 D.host.E)} (h : LevelClauses l pd I l₂) :
    I * conjIdeal H I = Ideal.span {(pd : 𝓞 D.host.E)} := by
  have h2 := l₂.prod
  rw [h.2.2.2.1, h.2.1, Ideal.map_mul, mul_mul_mul_comm, l.prod, Nat.cast_mul, ← Ideal.span_singleton_mul_span_singleton] at h2
  refine mul_left_cancel₀ ?_ h2
  have := l.three_le
  rw [Ne, Ideal.zero_eq_bot, Ideal.span_singleton_eq_bot, Nat.cast_eq_zero]
  omega
theorem conj_sup_span (I : Ideal (𝓞 D.host.E)) (n : ℕ) :
    conjIdeal H (I ⊔ Ideal.span {(n : 𝓞 D.host.E)}) = conjIdeal H I ⊔ Ideal.span {(n : 𝓞 D.host.E)} := by
  rw [conjIdeal, Ideal.map_sup, Ideal.map_span, Set.image_singleton, map_natCast, conjIdeal]
theorem sup_span_norm {I : Ideal (𝓞 D.host.E)} {pd n : ℕ} (h : I * conjIdeal H I = Ideal.span {(pd : 𝓞 D.host.E)})
    (hc : I ⊔ conjIdeal H I = ⊤) (hn : n ∣ pd) :
    (I ⊔ Ideal.span {(n : 𝓞 D.host.E)}) * conjIdeal H (I ⊔ Ideal.span {(n : 𝓞 D.host.E)}) =
      Ideal.span {(n : 𝓞 D.host.E)} := by
  rw [conj_sup_span]
  apply le_antisymm
  · rw [Ideal.sup_mul, Ideal.mul_sup, h]
    exact sup_le (sup_le (Ideal.span_singleton_le_span_singleton.2 (Nat.cast_dvd_cast hn)) Ideal.mul_le_right)
      Ideal.mul_le_left
  · conv_lhs => rw [← Ideal.mul_top (Ideal.span {(n : 𝓞 D.host.E)}), ← hc, Ideal.mul_sup]
    refine sup_le ?_ (Ideal.mul_mono le_sup_right le_sup_left)
    rw [mul_comm]
    exact Ideal.mul_mono le_sup_left le_sup_right
def cutLevel {l l₂ : Level H} {pd : ℕ} {I : Ideal (𝓞 D.host.E)} (h : LevelClauses l pd I l₂) {n : ℕ} (hn : n ∣ pd) :
    Level H where
  M := l.M * n
  three_le := by
    have h3 := l₂.three_le
    have hn0 : n ≠ 0 := by
      rintro rfl
      rw [h.2.1, zero_dvd_iff.1 hn] at h3
      omega
    exact l.three_le.trans (Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero hn0))
  odd := l₂.odd.of_dvd_nat (by rw [h.2.1]; exact Nat.mul_dvd_mul_left _ hn)
  Mb := l.Mb * (I ⊔ Ideal.span {(n : 𝓞 D.host.E)})
  fromK := by
    refine le_antisymm ?_ (Ideal.span_le.2 fun a ha => ha.1)
    conv_lhs => rw [Ideal.mul_sup, ← h.2.2.2.1, l₂.fromK, l.fromK, Ideal.span_mul_span']
    refine sup_le (Ideal.span_mono fun a ha => ⟨?_, ha.2⟩) (Ideal.span_mono ?_)
    · have h1 := ha.1
      rw [h.2.2.2.1] at h1
      exact Ideal.mul_mono_right le_sup_left h1
    · rintro _ ⟨a, ha, b, rfl, rfl⟩
      exact ⟨Ideal.mul_mem_mul ha.1 (Ideal.mem_sup_right (Ideal.mem_span_singleton_self _)),
        Subalgebra.mul_mem _ ha.2 (natCast_mem _ n)⟩
  prod := by
    have h1 := sup_span_norm h.norm h.2.2.2.2 hn
    rw [conjIdeal] at h1
    rw [Ideal.map_mul, mul_mul_mul_comm, l.prod, h1, Nat.cast_mul, Ideal.span_singleton_mul_span_singleton]
  coprime := by
    have hle : l₂.Mb ≤ l.Mb * (I ⊔ Ideal.span {(n : 𝓞 D.host.E)}) := by
      rw [h.2.2.2.1]; exact Ideal.mul_mono_right le_sup_left
    exact top_le_iff.1 (l₂.coprime.ge.trans (sup_le_sup hle (Ideal.map_mono hle)))
  A := l.A
  A_pos := l.A_pos
end Lev
def HalfAt (Pg Q : Finset (Place D)) (Mb I : Ideal (𝓞 D.host.E)) : Prop :=
  Mb = ∏ P ∈ Pg, P.asIdeal ∧ (∀ P ∈ Q, I ≤ P.asIdeal) ∧
    ∀ P, P ∈ Pg ∨ P ∈ Q → ((badInt D : ℕ) : 𝓞 D.host.E) ∉ P.asIdeal
def GuardAt (Q : Finset (Place D)) : Prop :=
  (∀ P ∈ Q, ∀ P' ∈ Q, (∃ p : ℕ, p.Prime ∧ (p : 𝓞 D.host.E) ∈ P.asIdeal ∧ (p : 𝓞 D.host.E) ∈ P'.asIdeal) →
    P.asIdeal.comap (algebraMap (𝓞 D.host.K) (𝓞 D.host.E)) = P'.asIdeal.comap (algebraMap (𝓞 D.host.K) (𝓞 D.host.E))) ∧
  ∀ P ∈ Q, ((badInt D : ℕ) : 𝓞 D.host.E) ∉ P.asIdeal
def CoverWithHalf {H : ModHost D} (l : Level H) (Pg Q : Finset (Place D)) : Prop :=
  ∃ (pd : ℕ) (I : Ideal (𝓞 D.host.E)) (l₂ : Level H), LevelClauses l pd I l₂ ∧ l₂.A = l.A ∧ HalfAt Pg Q l.Mb I
section Rec
variable {G : Type} [Group G] [Fintype G] {Pl0 T : Type} {A : Formalism.L2.DIV.FamIn D.what₂.LL G Pl0 T D.R.m}
  {Ks : Type} [Field Ks] [NumberField Ks] [Algebra Ks D.what₂.LL]
end Rec
def RowAll : Prop :=
  ∀ (D : D7) (G : Type) [Group G] [Fintype G] (Pl0 T : Type) (A : Formalism.L2.DIV.FamIn D.what₂.LL G Pl0 T D.R.m)
    (Ks : Type) [Field Ks] [NumberField Ks] [Algebra Ks D.what₂.LL] (R : RealDat D A Ks), R.toLevCh.Is A.μ0 →
    ∀ C : Core D, LawsM C → C.pb = R.C.P.pb → QGuard R → ∀ t : T,
      ∃ (pd : ℕ) (I : Ideal (𝓞 D.host.E)) (l₂ : Level C.Q.H),
        LevelClauses C.Q.l pd I l₂ ∧ l₂.A = C.Q.l.A ∧ HalfIs R t C.Q.l.Mb I
def RowEach : Prop :=
  ∀ (D : D7) (G : Type) [Group G] [Fintype G] (Pl0 T : Type) (A : Formalism.L2.DIV.FamIn D.what₂.LL G Pl0 T D.R.m)
    (Ks : Type) [Field Ks] [NumberField Ks] [Algebra Ks D.what₂.LL] (R : RealDat D A Ks), R.toLevCh.Is A.μ0 →
    ∀ C : Core D, LawsM C → C.pb = R.C.P.pb → ∀ t : T, GuardAt (R.Q t) →
      ∃ (pd : ℕ) (I : Ideal (𝓞 D.host.E)) (l₂ : Level C.Q.H),
        LevelClauses C.Q.l pd I l₂ ∧ l₂.A = C.Q.l.A ∧ HalfIs R t C.Q.l.Mb I
def RowChoices : Prop :=
  ∀ (D : D7) (T : Type) (L : LevCh D T) (μ0 : T), L.Is μ0 →
    ∀ (H : ModHost D) (l : Level H), IsDesignLevel L.C.P H l →
      (∀ t, GuardAt (L.Q t)) → ∀ t : T, CoverWithHalf l L.Pg (L.Q t)
def RealAll : Prop :=
  ∀ (D : D7) (G : Type) [Group G] [Fintype G] (Pl0 T : Type) (A : Formalism.L2.DIV.FamIn D.what₂.LL G Pl0 T D.R.m)
    (Ks : Type) [Field Ks] [NumberField Ks] [Algebra Ks D.what₂.LL] (R : RealDat D A Ks), R.toLevCh.Is A.μ0 →
    ∀ C : Core D, LawsM C → C.pb = R.C.P.pb →
      (∀ t, TwistGuard D (R.Q t)) → ∀ t : T, HalvesAt C.Q.l R.Pg (R.Q t)
def restrict {T T' : Type} (L : LevCh D T) (f : T' → T) : LevCh D T' :=
  { L with xiH := fun t => L.xiH (f t), xi := fun t => L.xi (f t), Q := fun t => L.Q (f t), xiR := fun t => L.xiR (f t) }
end GlobalTheory.HalfCompare


