-- Prove2me | Definitions.hex_10.hex_24.Def_Formalism_LocalToGlobal_Columns_DecoFin
-- name    : Formalism_LocalToGlobal_Columns_DecoFin
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-03T06:33:55.591419+00:00
-- url     : https://prove2.me/theorems/10247185-373f-5b44-9171-7cbae35d1928
-- title:
--   Deco Fin
-- statement:
--   Definitions and structural lemmas for Deco Fin, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/DecoFin.lean

import Mathlib
import Definitions.hex_17.hex_dc.Def_Formalism_LocalToGlobal_Columns_StdLatUnimodular
import Definitions.hex_9f.hex_d8.Def_Formalism_LocalToGlobal_Columns_BaseLemmas
import Definitions.hex_ef.hex_cf.Def_Formalism_HermitianLattices_FinalNeighbourConstruct
import Definitions.hex_3f.hex_f5.Def_Formalism_SatakeDualWeyl_KpqSubgroupCompact
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_6d.hex_1a.Thm_Formalism_HermitianLatticesTheory_dualLattice
import Theorems.hex_c9.hex_a7.Thm_Formalism_HermitianLatticesTheory_neighbourConstruct_key
import Theorems.hex_e3.hex_e6.Thm_Formalism_HermitianLatticesTheory_neighbourConstruct_mem_inv
import Theorems.hex_24.hex_60.Thm_Formalism_L2_Col_IntAt_add
import Theorems.hex_54.hex_02.Thm_Formalism_L2_Col_IntAt_mul
import Theorems.hex_a1.hex_e4.Thm_Formalism_L2_Host_algC_coe
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
import Theorems.hex_7f.hex_fe.Thm_Formalism_UG_Final_KpqSubgroupCompact
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.FrobeniusOrbits.galEquiv_apply
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply
attribute [local simp] Formalism.H.dualEquiv_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.HC.HostRaw.jOf_coe
attribute [local simp] Formalism.L2.Host.algC_coe
attribute [local simp] Formalism.L2.Host.jOf_coe
attribute [local simp] Formalism.L2.Host.restr_apply


set_option autoImplicit false
open NumberField IsDedekindDomain Module
noncomputable section
namespace Formalism.L2.Col
open Formalism.HermitianLatticesTheory
section Fin
variable {E : Type} [Field E] [NumberField E] [StarRing E] {n : ℕ}
  {ST SG : Finset (HeightOneSpectrum (𝓞 E))}
variable (E) in

def PosStar : Prop := ∀ a : E, a ≠ 0 → 0 < Algebra.trace ℚ E (star a * a)
theorem star_range (r : 𝓞 E) : star (algebraMap (𝓞 E) E r) ∈ Set.range (algebraMap (𝓞 E) E) := ⟨RingOfIntegers.mapRingHom (starRingEnd E) r, rfl⟩
end Fin
section Orbits
variable {E : Type} [Field E] [NumberField E] [StarRing E] {n : ℕ}
  {ST SG : Finset (HeightOneSpectrum (𝓞 E))}
instance finite_quot (P : HeightOneSpectrum (𝓞 E)) : Finite (𝓞 E ⧸ P.asIdeal) :=
  Ideal.finiteQuotientOfFreeOfNeBot P.asIdeal P.ne_bot
theorem mem_localized_of_mem (Q : HeightOneSpectrum (𝓞 E)) (N : Submodule (𝓞 E) (Sp E n))
    {x : Sp E n} (hx : x ∈ N) : x ∈ localization₂ Q.asIdeal N :=
  show ∃ s ∈ Q.asIdeal.primeCompl, s • x ∈ N from ⟨1, Q.asIdeal.primeCompl.one_mem, by rwa [one_smul]⟩
end Orbits
section Glue
variable {E : Type} [Field E] [NumberField E] [StarRing E] {n : ℕ}
variable (E) in

def cO : 𝓞 E →+* 𝓞 E := RingOfIntegers.mapRingHom (starRingEnd E)
theorem algebraMap_cO (r : 𝓞 E) : algebraMap (𝓞 E) E (cO E r) = star (algebraMap (𝓞 E) E r) := rfl
theorem cO_cO (r : 𝓞 E) : cO E (cO E r) = r := by
  apply IsFractionRing.injective (𝓞 E) E
  rw [algebraMap_cO, algebraMap_cO, star_star]
theorem conjIdeal_eq (P : Ideal (𝓞 E)) : conjIdeal (K := E) P = P.comap (cO E) := by
  have hset : {r : 𝓞 E | ∃ s ∈ P, algebraMap (𝓞 E) E r = star (algebraMap (𝓞 E) E s)} =
      (P.comap (cO E) : Set (𝓞 E)) := by
    ext r
    simp only [Set.mem_setOf_eq, SetLike.mem_coe, Ideal.mem_comap]
    constructor
    · rintro ⟨s, hs, h⟩
      have hrs : cO E r = s := by
        apply IsFractionRing.injective (𝓞 E) E
        rw [algebraMap_cO, h, star_star]
      rw [hrs]
      exact hs
    · intro h
      exact ⟨cO E r, h, by rw [algebraMap_cO, star_star]⟩
  show Ideal.span {r : 𝓞 E | ∃ s ∈ P, algebraMap (𝓞 E) E r = star (algebraMap (𝓞 E) E s)} = _
  rw [hset, Ideal.span_eq]
theorem hStd_nondeg : (hStd E n).Nondegenerate := by
  refine ⟨fun x hx => ?_, fun y hy => ?_⟩
  · funext i
    have h1 := hx (Pi.single i 1)
    simpa [hStd, Pi.single_apply] using h1
  · funext i
    have h1 := hy (Pi.single i 1)
    simp only [hStd, LinearMap.mk₂'ₛₗ_apply] at h1
    rw [Finset.sum_eq_single i (fun j _ hj => by rw [Pi.single_eq_of_ne hj, star_zero, zero_mul])
      (fun h => absurd (Finset.mem_univ i) h), Pi.single_eq_same, star_one, one_mul] at h1
    exact h1
theorem hStd_osmul_left (r : 𝓞 E) (x y : Sp E n) : hStd E n (r • x) y = hStd E n x (cO E r • y) := by
  simp only [hStd, LinearMap.mk₂'ₛₗ_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Pi.smul_apply, Algebra.smul_def, star_mul', algebraMap_cO]
  ring
theorem mem_dual_lemma_2 (L : Submodule (𝓞 E) (Sp E n)) (y : Sp E n) :
    y ∈ dual (hStd E n) L ↔ ∀ x ∈ L, hStd E n x y ∈ (1 : Submodule (𝓞 E) E) := by
  simp only [dual, Formalism.E.hdual, Submodule.mem_iInf, Submodule.mem_comap,
    LinearMap.restrictScalars_apply]
theorem dual_anti {L M : Submodule (𝓞 E) (Sp E n)} (h : L ≤ M) :
    dual (hStd E n) M ≤ dual (hStd E n) L := by
  intro y hy
  rw [mem_dual_lemma_2] at hy ⊢
  exact fun x hx => hy x (h hx)
theorem hStd_symm_lemma_8 : (hStd E n).IsSymm := by
  first
  | exact fun x y => by
      simp only [hStd, LinearMap.mk₂'ₛₗ_apply, map_sum, map_mul, starRingEnd_apply, star_star]
      exact Finset.sum_congr rfl fun i _ => mul_comm _ _
  | exact ⟨fun x y => by
      simp only [hStd, LinearMap.mk₂'ₛₗ_apply, map_sum, map_mul, starRingEnd_apply, star_star]
      exact Finset.sum_congr rfl fun i _ => mul_comm _ _⟩
theorem dual_dual {L : Submodule (𝓞 E) (Sp E n)} (hL : Submodule.IsLattice E L) :
    dual (hStd E n) (dual (hStd E n) L) = L := by
  exact (dualLattice (𝓞 E) E (Sp E n) (hStd E n) hStd_symm_lemma_8 hStd_nondeg star_range L hL).2.1
theorem dual_lattice {L : Submodule (𝓞 E) (Sp E n)} (hL : Submodule.IsLattice E L) :
    Submodule.IsLattice E (dual (hStd E n) L) := by
  exact (dualLattice (𝓞 E) E (Sp E n) (hStd E n) hStd_symm_lemma_8 hStd_nondeg star_range L hL).1
theorem mem_dual_sup (L M : Submodule (𝓞 E) (Sp E n)) (y : Sp E n) :
    y ∈ dual (hStd E n) (L ⊔ M) ↔ y ∈ dual (hStd E n) L ∧ y ∈ dual (hStd E n) M := by
  rw [mem_dual_lemma_2, mem_dual_lemma_2, mem_dual_lemma_2]
  constructor
  · intro h
    exact ⟨fun x hx => h x (Submodule.mem_sup_left hx), fun x hx => h x (Submodule.mem_sup_right hx)⟩
  · rintro ⟨h1, h2⟩ x hx
    obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.mp hx
    rw [map_add, LinearMap.add_apply]
    exact Submodule.add_mem _ (h1 a ha) (h2 b hb)
theorem mem_dual_smul (I : Ideal (𝓞 E)) (D : Submodule (𝓞 E) (Sp E n)) (y : Sp E n) :
    y ∈ dual (hStd E n) (I • D) ↔ ∀ p ∈ I, cO E p • y ∈ dual (hStd E n) D := by
  rw [mem_dual_lemma_2]
  constructor
  · intro h p hp
    rw [mem_dual_lemma_2]
    intro x hx
    rw [← hStd_osmul_left]
    exact h _ (Submodule.smul_mem_smul hp hx)
  · intro h z hz
    refine Submodule.smul_induction_on hz ?_ ?_
    · intro p hp x hx
      rw [hStd_osmul_left]
      exact (mem_dual_lemma_2 D _).mp (h p hp) x hx
    · intro a b ha hb
      rw [map_add, LinearMap.add_apply]
      exact Submodule.add_mem _ ha hb
theorem lattice_between {B M D : Submodule (𝓞 E) (Sp E n)} (hB : Submodule.IsLattice E B)
    (hD : Submodule.IsLattice E D) (h1 : B ≤ M) (h2 : M ≤ D) : Submodule.IsLattice E M :=
  ⟨Submodule.FG.of_le hD.fg h2, by
    rw [eq_top_iff, ← hB.span_eq_top]
    exact Submodule.span_mono h1⟩
theorem glue_unimodular {I J : Ideal (𝓞 E)} (hIJ : ∀ p ∈ I, cO E p ∈ J) (hJI : ∀ p ∈ J, cO E p ∈ I)
    (hcop : ∃ e ∈ I, ∃ e' ∈ J, e + e' = 1) {N B : Submodule (𝓞 E) (Sp E n)}
    (hN : IsUnimodular (hStd E n) N) (hB : Submodule.IsLattice E B) (hBN : B ≤ N)
    (hIN : I • N ≤ B) :
    Submodule.IsLattice E (B ⊔ I • dual (hStd E n) B) ∧
      IsUnimodular (hStd E n) (B ⊔ I • dual (hStd E n) B) := by
  set D := dual (hStd E n) B with hD
  have hND : N ≤ D := by
    have := dual_anti hBN
    rwa [show dual (hStd E n) N = N from hN] at this
  have hJD : ∀ p ∈ J, ∀ u ∈ D, p • u ∈ N := by
    intro p hp u hu
    rw [← show dual (hStd E n) N = N from hN, mem_dual]
    intro y hy
    have e : hStd E n y (p • u) = hStd E n (cO E p • y) u := by
      rw [hStd_osmul_left, cO_cO]
    rw [e]
    exact (mem_dual B u).1 hu _ (hIN (Submodule.smul_mem_smul (hJI p hp) hy))
  have hDD : dual (hStd E n) D = B := dual_dual hB
  have hID : I • D ≤ D := Submodule.smul_le.2 fun r _ u hu => D.smul_mem r hu
  refine ⟨lattice_between hB (dual_lattice hB) le_sup_left (sup_le (hBN.trans hND) hID), ?_⟩
  change dual (hStd E n) (B ⊔ I • D) = B ⊔ I • D
  apply le_antisymm
  · intro y hy
    obtain ⟨hy1, hy2⟩ := (mem_dual_sup _ _ y).1 hy
    rw [mem_dual_smul, hDD] at hy2
    obtain ⟨e, he, e', he', hee⟩ := hcop
    have : y = e' • y + e • y := by rw [← add_smul, add_comm e' e, hee, one_smul]
    rw [this]
    refine Submodule.add_mem_sup ?_ (Submodule.smul_mem_smul he hy1)
    have := hy2 (cO E e') (hJI e' he')
    rwa [cO_cO] at this
  · refine sup_le ?_ (Submodule.smul_le.2 ?_)
    · intro y hy
      rw [mem_dual_sup, mem_dual_smul, hDD]
      exact ⟨hND (hBN hy), fun p _ => B.smul_mem _ hy⟩
    · intro p' hp' u hu
      rw [mem_dual_sup, mem_dual_smul, hDD]
      refine ⟨D.smul_mem _ hu, fun p hp => ?_⟩
      rw [smul_comm]
      exact hIN (Submodule.smul_mem_smul hp' (hJD _ (hIJ p hp) u hu))
end Glue
section Moves2
variable {E : Type} [Field E] [NumberField E] [StarRing E] {n : ℕ}
  {ST SG : Finset (HeightOneSpectrum (𝓞 E))}
def conjPrime₂ (P : HeightOneSpectrum (𝓞 E)) : HeightOneSpectrum (𝓞 E) where
  asIdeal := P.asIdeal.comap (cO E)
  isPrime := Ideal.comap_isPrime _ _
  ne_bot := by
    obtain ⟨p, hp, hp0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot P.ne_bot
    intro h
    have h1 : cO E p ∈ P.asIdeal.comap (cO E) := by
      rw [Ideal.mem_comap, cO_cO]; exact hp
    rw [h, Ideal.mem_bot] at h1
    apply hp0
    rw [← cO_cO p, h1, map_zero]
theorem mem_conjP (P : HeightOneSpectrum (𝓞 E)) (r : 𝓞 E) :
    r ∈ (conjPrime₂ P).asIdeal ↔ cO E r ∈ P.asIdeal := Iff.rfl
theorem conjIdeal_asIdeal (P : HeightOneSpectrum (𝓞 E)) :
    conjIdeal (K := E) P.asIdeal = (conjPrime₂ P).asIdeal := conjIdeal_eq P.asIdeal
theorem exists_mem_notMem {P Q : HeightOneSpectrum (𝓞 E)} (h : P ≠ Q) :
    ∃ s ∈ P.asIdeal, s ∉ Q.asIdeal := by
  by_contra hc
  push_neg at hc
  apply h
  exact HeightOneSpectrum.ext (P.isMaximal.eq_of_le Q.isPrime.ne_top hc)
theorem exists_coprime {P Q : HeightOneSpectrum (𝓞 E)} (h : P ≠ Q) :
    ∃ e ∈ P.asIdeal, ∃ e' ∈ Q.asIdeal, e + e' = 1 := by
  have hne : P.asIdeal ≠ Q.asIdeal := fun e => h (HeightOneSpectrum.ext e)
  have h1 : P.asIdeal ⊔ Q.asIdeal = ⊤ := Ideal.IsMaximal.coprime_of_ne P.isMaximal Q.isMaximal hne
  have h2 : (1 : 𝓞 E) ∈ P.asIdeal ⊔ Q.asIdeal := by
    rw [h1]
    exact Submodule.mem_top
  obtain ⟨e, he, e', he', hsum⟩ := Submodule.mem_sup.mp h2
  exact ⟨e, he, e', he', hsum⟩
def SameAt (Q : HeightOneSpectrum (𝓞 E)) (N N' : Submodule (𝓞 E) (Sp E n)) : Prop :=
  ∃ a ∉ Q.asIdeal, ∃ a' ∉ Q.asIdeal, (∀ x ∈ N', a • x ∈ N) ∧ ∀ x ∈ N, a' • x ∈ N'
theorem localization_le_of_smul_mem {Q : HeightOneSpectrum (𝓞 E)} {M N : Submodule (𝓞 E) (Sp E n)} {a : 𝓞 E}
    (ha : a ∉ Q.asIdeal) (h : ∀ x ∈ M, a • x ∈ N) : localization₂ Q.asIdeal M ≤ localization₂ Q.asIdeal N := by
  intro x hx
  obtain ⟨s, hs, hsx⟩ := (show ∃ s ∈ Q.asIdeal.primeCompl, s • x ∈ M from hx)
  show ∃ s ∈ Q.asIdeal.primeCompl, s • x ∈ N
  refine ⟨a * s, Q.asIdeal.primeCompl.mul_mem (Ideal.mem_primeCompl_iff.mpr ha) hs, ?_⟩
  rw [mul_smul]
  exact h _ hsx
theorem SameAt.localization_eq {Q : HeightOneSpectrum (𝓞 E)} {N N' : Submodule (𝓞 E) (Sp E n)}
    (h : SameAt Q N N') : localization₂ Q.asIdeal N' = localization₂ Q.asIdeal N := by
  obtain ⟨a, ha, a', ha', h1, h2⟩ := h
  exact le_antisymm (localization_le_of_smul_mem ha h1) (localization_le_of_smul_mem ha' h2)
theorem mem_smul_of_loc {Q : HeightOneSpectrum (𝓞 E)} {M : Submodule (𝓞 E) (Sp E n)} {x : Sp E n}
    (hx : x ∈ M) {s : 𝓞 E} (hs : s ∉ Q.asIdeal) (h : s • x ∈ Q.asIdeal • M) : x ∈ Q.asIdeal • M := by
  obtain ⟨t, q, hq, hst⟩ := Q.isMaximal.exists_inv hs
  have hx' : x = t • (s • x) + q • x := by
    rw [← mul_smul, ← add_smul, hst, one_smul]
  rw [hx']
  exact Submodule.add_mem _ (Submodule.smul_mem _ t h) (Submodule.smul_mem_smul hq hx)
theorem lattice_of_smul {N B D : Submodule (𝓞 E) (Sp E n)} (hN : Submodule.IsLattice E N)
    (hD : Submodule.IsLattice E D) (hBD : B ≤ D) {p : 𝓞 E} (hp : p ≠ 0) (h : ∀ x ∈ N, p • x ∈ B) :
    Submodule.IsLattice E B := by
  refine ⟨Submodule.FG.of_le hD.fg hBD, ?_⟩
  rw [eq_top_iff, ← hN.span_eq_top, Submodule.span_le]
  intro x hx
  have hp' : algebraMap (𝓞 E) E p ≠ 0 := by
    rwa [Ne, FaithfulSMul.algebraMap_eq_zero_iff]
  have : x = (algebraMap (𝓞 E) E p)⁻¹ • (p • x) := by
    rw [← algebraMap_smul E p x, smul_smul, inv_mul_cancel₀ hp', one_smul]
  rw [this]
  exact Submodule.smul_mem _ _ (Submodule.subset_span (h x hx))
theorem conj_smul_dual_mem {I : Ideal (𝓞 E)} {N B : Submodule (𝓞 E) (Sp E n)}
    (hN : IsUnimodular (hStd E n) N) (hIN : I • N ≤ B) {p : 𝓞 E} (hp : cO E p ∈ I) {u : Sp E n}
    (hu : u ∈ dual (hStd E n) B) : p • u ∈ N := by
  have hN' : dual (hStd E n) N = N := hN
  rw [← hN', mem_dual_lemma_2]
  intro x hx
  have e : hStd E n x (p • u) = hStd E n (cO E p • x) u := by
    rw [hStd_osmul_left, cO_cO]
  rw [e]
  exact (mem_dual_lemma_2 B u).mp hu _ (hIN (Submodule.smul_mem_smul hp hx))
def Deco.repl (d : Deco E n ST SG) (P : ST) (N' : Submodule (𝓞 E) (Sp E n))
    (f' : Sp E n → 𝓞 E ⧸ P.1.asIdeal) : Deco E n ST SG where
  N := N'
  f := open Classical in Function.update d.f P f'
  be := d.be
theorem Deco.Ok.f_zero {d : Deco E n ST SG} (hd : d.Ok) (P : ST) : d.f P 0 = 0 := by
  have h0 := hd.f_smul P 0 0 (Submodule.zero_mem _)
  simpa using h0
theorem Deco.Ok.repl {d : Deco E n ST SG} (hd : d.Ok) (P : ST) {N' : Submodule (𝓞 E) (Sp E n)}
    {f' : Sp E n → 𝓞 E ⧸ P.1.asIdeal} (hlat : Submodule.IsLattice E N')
    (huni : IsUnimodular (hStd E n) N') (hST : ∀ Q : ST, Q ≠ P → SameAt Q.1 d.N N')
    (hSG : ∀ w : SG, SameAt w.1 d.N N')
    (f_add : ∀ x ∈ localization₂ P.1.asIdeal N', ∀ y ∈ localization₂ P.1.asIdeal N', f' (x + y) = f' x + f' y)
    (f_smul : ∀ (a : 𝓞 E), ∀ x ∈ localization₂ P.1.asIdeal N',
      f' (a • x) = Ideal.Quotient.mk P.1.asIdeal a * f' x)
    (f_off : ∀ x, x ∉ localization₂ P.1.asIdeal N' → f' x = 0) (f_ne : ∃ x ∈ N', f' x ≠ 0) :
    (d.repl P N' f').Ok := by
  have hfne : ∀ Q : ST, Q ≠ P → (d.repl P N' f').f Q = d.f Q := fun Q hQ => by
    simp [Deco.repl, hQ]
  have hfP : (d.repl P N' f').f P = f' := by
    simp [Deco.repl]
  have hloc : ∀ Q : ST, Q ≠ P → localization₂ Q.1.asIdeal N' = localization₂ Q.1.asIdeal d.N := fun Q hQ =>
    (hST Q hQ).localization_eq
  refine ⟨hlat, huni, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro Q x hx y hy
    by_cases hQ : Q = P
    · subst hQ
      rw [hfP]
      exact f_add x hx y hy
    · have hx' : x ∈ localization₂ Q.1.asIdeal d.N := by rw [← hloc Q hQ]; exact hx
      have hy' : y ∈ localization₂ Q.1.asIdeal d.N := by rw [← hloc Q hQ]; exact hy
      rw [hfne Q hQ]
      exact hd.f_add Q x hx' y hy'
  · intro Q c x hx
    by_cases hQ : Q = P
    · subst hQ
      rw [hfP]
      exact f_smul c x hx
    · have hx' : x ∈ localization₂ Q.1.asIdeal d.N := by rw [← hloc Q hQ]; exact hx
      rw [hfne Q hQ]
      exact hd.f_smul Q c x hx'
  · intro Q x hx
    by_cases hQ : Q = P
    · subst hQ
      rw [hfP]
      exact f_off x hx
    · rw [hfne Q hQ]
      refine hd.f_off Q x fun hx' => hx ?_
      show x ∈ localization₂ Q.1.asIdeal N'
      rw [hloc Q hQ]
      exact hx'
  · intro Q
    by_cases hQ : Q = P
    · subst hQ
      rw [hfP]
      exact f_ne
    · obtain ⟨a, ha, a', ha', h1, h2⟩ := hST Q hQ
      obtain ⟨x, hx, hfx⟩ := hd.f_ne Q
      refine ⟨a' • x, h2 x hx, ?_⟩
      rw [hfne Q hQ, hd.f_smul Q a' x (mem_localized_of_mem _ _ hx)]
      exact mul_ne_zero (fun h0 => ha' (Ideal.Quotient.eq_zero_iff_mem.mp h0)) hfx
  · intro w x hx y hy
    have hl := (hSG w).localization_eq
    have hx' : x ∈ localization₂ w.1.asIdeal d.N := by rw [← hl]; exact hx
    have hy' : y ∈ localization₂ w.1.asIdeal d.N := by rw [← hl]; exact hy
    exact hd.be_add w x hx' y hy'
  · intro w c x hx
    have hl := (hSG w).localization_eq
    have hx' : x ∈ localization₂ w.1.asIdeal d.N := by rw [← hl]; exact hx
    exact hd.be_smul w c x hx'
  · intro w x hx
    have hl := (hSG w).localization_eq
    refine hd.be_off w x fun hx' => hx ?_
    show x ∈ localization₂ w.1.asIdeal N'
    rw [hl]
    exact hx'
  · intro w c
    obtain ⟨a, ha, a', ha', h1, h2⟩ := hSG w
    haveI := w.1.isMaximal
    letI := Ideal.Quotient.field w.1.asIdeal
    have hne : Ideal.Quotient.mk w.1.asIdeal a' ≠ 0 := fun h0 =>
      ha' (Ideal.Quotient.eq_zero_iff_mem.mp h0)
    obtain ⟨x, hx, hbx⟩ := hd.be_surj w ((Ideal.Quotient.mk w.1.asIdeal a')⁻¹ • c)
    refine ⟨a' • x, h2 x hx, ?_⟩
    show d.be w (a' • x) = c
    rw [hd.be_smul w a' x (mem_localized_of_mem _ _ hx), hbx, smul_smul, mul_inv_cancel₀ hne, one_smul]
  · intro w x hx hbx
    obtain ⟨a, ha, a', ha', h1, h2⟩ := hSG w
    have hl := (hSG w).localization_eq
    have hxl : x ∈ localization₂ w.1.asIdeal d.N := by rw [← hl]; exact mem_localized_of_mem _ _ hx
    have hb : d.be w (a • x) = 0 := by
      have hbx' : d.be w x = 0 := hbx
      rw [hd.be_smul w a x hxl, hbx', smul_zero]
    have hax : a • x ∈ w.1.asIdeal • d.N := hd.be_ker w _ (h1 x hx) hb
    have key : (a' * a) • x ∈ w.1.asIdeal • N' := by
      rw [mul_smul]
      refine Submodule.smul_induction_on hax ?_ ?_
      · intro p hp y hy
        rw [smul_comm]
        exact Submodule.smul_mem_smul hp (h2 y hy)
      · intro u v hu hv
        rw [smul_add]
        exact Submodule.add_mem _ hu hv
    exact mem_smul_of_loc hx (fun hm => (w.1.isPrime.mem_or_mem hm).elim ha' ha) key
theorem Deco.Ok.mem_kerAt {d : Deco E n ST SG} (hd : d.Ok) (P : ST) (x : Sp E n) :
    x ∈ d.kerAt P ↔ x ∈ d.N ∧ d.f P x = 0 := by
  constructor
  · intro hx
    induction hx using Submodule.span_induction with
    | mem y hy => exact hy
    | zero => exact ⟨Submodule.zero_mem _, hd.f_zero P⟩
    | add y z _ _ hy hz =>
      refine ⟨Submodule.add_mem _ hy.1 hz.1, ?_⟩
      rw [hd.f_add P y (mem_localized_of_mem P.1 d.N hy.1) z (mem_localized_of_mem P.1 d.N hz.1), hy.2, hz.2, add_zero]
    | smul a y _ hy =>
      refine ⟨Submodule.smul_mem _ a hy.1, ?_⟩
      rw [hd.f_smul P a y (mem_localized_of_mem P.1 d.N hy.1), hy.2, mul_zero]
  · intro hx
    exact Submodule.subset_span hx
structure MoveHyp (ST SG : Finset (HeightOneSpectrum (𝓞 E))) (P : ST) : Prop where
  ne : conjPrime₂ P.1 ≠ P.1
  st : ∀ Q : ST, Q.1 ≠ conjPrime₂ P.1
  sg : ∀ w : SG, w.1 ≠ P.1 ∧ w.1 ≠ conjPrime₂ P.1
theorem Deco.Ok.dnN_spec {d : Deco E n ST SG} (hd : d.Ok) (P : ST) (hne : conjPrime₂ P.1 ≠ P.1) :
    Submodule.IsLattice E (d.dnN P) ∧ IsUnimodular (hStd E n) (d.dnN P) ∧
      (∀ Q : HeightOneSpectrum (𝓞 E), Q ≠ P.1 → Q ≠ conjPrime₂ P.1 → SameAt Q d.N (d.dnN P)) ∧
      localization₂ P.1.asIdeal (d.dnN P) = localization₂ P.1.asIdeal (d.kerAt P) := by
  have hBN : d.kerAt P ≤ d.N := fun x hx => ((hd.mem_kerAt P x).1 hx).1
  have hIN : P.1.asIdeal • d.N ≤ d.kerAt P := by
    rw [Submodule.smul_le]
    intro r hr y hy
    rw [hd.mem_kerAt]
    refine ⟨Submodule.smul_mem _ r hy, ?_⟩
    rw [hd.f_smul P r y (le_locP _ _ hy), Ideal.Quotient.eq_zero_iff_mem.2 hr, zero_mul]
  obtain ⟨p, hp, hp0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot P.1.ne_bot
  have hB : Submodule.IsLattice E (d.kerAt P) :=
    lattice_of_smul hd.lat hd.lat hBN hp0 fun x hx => hIN (Submodule.smul_mem_smul hp hx)
  obtain ⟨e, he, e', he', hee⟩ := exists_coprime hne.symm
  obtain ⟨h1, h2⟩ := glue_unimodular (I := P.1.asIdeal) (J := (conjPrime₂ P.1).asIdeal)
    (fun p hp => by rw [mem_conjP, cO_cO]; exact hp) (fun p hp => hp) ⟨e, he, e', he', hee⟩
    hd.uni hB hBN hIN
  have hbar : ∀ a ∈ (conjPrime₂ P.1).asIdeal, ∀ x ∈ d.dnN P, a • x ∈ d.kerAt P := by
    intro a ha x hx
    obtain ⟨y, hy, z, hz, rfl⟩ := Submodule.mem_sup.1 hx
    rw [smul_add]
    refine Submodule.add_mem _ (Submodule.smul_mem _ a hy) ?_
    refine Submodule.smul_induction_on hz (fun r hr u hu => ?_) (fun u v hu hv => ?_)
    · rw [smul_comm]
      exact hIN (Submodule.smul_mem_smul hr (conj_smul_dual_mem hd.uni hIN ha hu))
    · rw [smul_add]
      exact Submodule.add_mem _ hu hv
  refine ⟨h1, h2, ?_, ?_⟩
  · intro Q hQ hQ'
    obtain ⟨a, ha, haQ⟩ := exists_mem_notMem (Ne.symm hQ')
    obtain ⟨a', ha', haQ'⟩ := exists_mem_notMem (Ne.symm hQ)
    exact ⟨a, haQ, a', haQ', fun x hx => hBN (hbar a ha x hx), fun x hx =>
      (le_sup_left : d.kerAt P ≤ d.dnN P) (hIN (Submodule.smul_mem_smul ha' hx))⟩
  · obtain ⟨a, ha, haP⟩ := exists_mem_notMem hne
    exact le_antisymm (localization_le_of_smul_mem haP (hbar a ha))
      (localization_le_of_smul_mem (one_notMem P.1) fun x hx => by
        rw [one_smul]; exact (le_sup_left : d.kerAt P ≤ d.dnN P) hx)
theorem Deco.Ok.dn {d : Deco E n ST SG} (hd : d.Ok) (P : ST) (hP : MoveHyp ST SG P)
    {f' : Sp E n → 𝓞 E ⧸ P.1.asIdeal}
    (f_add : ∀ x ∈ localization₂ P.1.asIdeal (d.dnN P), ∀ y ∈ localization₂ P.1.asIdeal (d.dnN P),
      f' (x + y) = f' x + f' y)
    (f_smul : ∀ (a : 𝓞 E), ∀ x ∈ localization₂ P.1.asIdeal (d.dnN P),
      f' (a • x) = Ideal.Quotient.mk P.1.asIdeal a * f' x)
    (f_off : ∀ x, x ∉ localization₂ P.1.asIdeal (d.dnN P) → f' x = 0) (f_ne : ∃ x ∈ d.dnN P, f' x ≠ 0) :
    (d.dn P f').Ok := by
  have hs := hd.dnN_spec P hP.ne
  exact hd.repl P hs.1 hs.2.1 (fun Q hQ => hs.2.2.1 Q.1 (fun h => hQ (Subtype.ext h)) (hP.st Q))
    (fun w => hs.2.2.1 w.1 (hP.sg w).1 (hP.sg w).2) f_add f_smul f_off f_ne
end Moves2
section Up
variable {E : Type} [Field E] [NumberField E] [StarRing E] {n : ℕ}
  {ST SG : Finset (HeightOneSpectrum (𝓞 E))}
theorem smul_upA_mem {P : Ideal (𝓞 E)} {N : Submodule (𝓞 E) (Sp E n)} {x : Sp E n} (hx : x ∈ N)
    {p : 𝓞 E} (hp : p ∈ P) {z : Sp E n} (hz : z ∈ upA P N x) : p • z ∈ N := by
  unfold upA at hz
  obtain ⟨y, hy, w, hw, rfl⟩ := Submodule.mem_sup.mp hz
  rw [smul_add]
  refine Submodule.add_mem _ (Submodule.smul_mem _ p hy) ?_
  clear hz
  induction hw using Submodule.span_induction with
  | mem v hv =>
    obtain ⟨a, ha, rfl⟩ := hv
    obtain ⟨r, hr⟩ := (neighbourConstruct_mem_inv.mp ha) p hp
    have e : p • a • x = r • x := by
      rw [← algebraMap_smul E r x, hr, ← algebraMap_smul E p (a • x), smul_smul]
    rw [e]
    exact Submodule.smul_mem _ r hx
  | zero =>
    rw [smul_zero]
    exact Submodule.zero_mem _
  | add v v' _ _ hv hv' =>
    rw [smul_add]
    exact Submodule.add_mem _ hv hv'
  | smul c v _ hv =>
    rw [smul_comm]
    exact Submodule.smul_mem _ c hv
theorem upN_spec {N : Submodule (𝓞 E) (Sp E n)} (hlat : Submodule.IsLattice E N)
    (huni : IsUnimodular (hStd E n) N) (P : HeightOneSpectrum (𝓞 E)) (hne : conjPrime₂ P ≠ P)
    {x : Sp E n} (hx : x ∈ N) :
    Submodule.IsLattice E (upN P.asIdeal N x) ∧ IsUnimodular (hStd E n) (upN P.asIdeal N x) ∧
      (∀ Q : HeightOneSpectrum (𝓞 E), Q ≠ P → Q ≠ conjPrime₂ P → SameAt Q N (upN P.asIdeal N x)) ∧
      upN P.asIdeal N x ≤ upA P.asIdeal N x ∧
      (conjPrime₂ P).asIdeal • upA P.asIdeal N x ≤ upN P.asIdeal N x := by
  set A := upA P.asIdeal N x with hA
  have hNA : N ≤ A := le_sup_left
  have hdN : dual (hStd E n) N = N := huni
  obtain ⟨pb, hpb, hpb0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (conjPrime₂ P).ne_bot
  have hPN : Submodule.IsLattice E ((conjPrime₂ P).asIdeal • N) :=
    lattice_of_smul hlat hlat (Submodule.smul_le.2 fun r _ y hy => N.smul_mem r hy) hpb0
      fun y hy => Submodule.smul_mem_smul hpb hy
  have hAle : A ≤ dual (hStd E n) ((conjPrime₂ P).asIdeal • N) := by
    intro z hz
    rw [mem_dual_smul, hdN]
    intro p hp
    exact smul_upA_mem hx ((mem_conjP P p).1 hp) hz
  have hAlat : Submodule.IsLattice E A := lattice_between hlat (dual_lattice hPN) hNA hAle
  have hBN : dual (hStd E n) A ≤ N := by
    have := dual_anti hNA
    rwa [hdN] at this
  have hIN : (conjPrime₂ P).asIdeal • N ≤ dual (hStd E n) A := by
    have := dual_anti hAle
    rwa [dual_dual hPN] at this
  obtain ⟨e, he, e', he', hee⟩ := exists_coprime hne
  obtain ⟨h1, h2⟩ := glue_unimodular (I := (conjPrime₂ P).asIdeal) (J := P.asIdeal)
    (fun p hp => hp) (fun p hp => by rw [mem_conjP, cO_cO]; exact hp) ⟨e, he, e', he', hee⟩
    huni (dual_lattice hAlat) hBN hIN
  rw [dual_dual hAlat] at h1 h2
  have hN' : upN P.asIdeal N x = dual (hStd E n) A ⊔ (conjPrime₂ P).asIdeal • A := by
    rw [upN, conjIdeal_asIdeal]
  rw [hN']
  have hle : dual (hStd E n) A ⊔ (conjPrime₂ P).asIdeal • A ≤ A :=
    sup_le (hBN.trans hNA) (Submodule.smul_le.2 fun r _ y hy => A.smul_mem r hy)
  refine ⟨h1, h2, ?_, hle, le_sup_right⟩
  intro Q hQ hQ'
  obtain ⟨a, ha, haQ⟩ := exists_mem_notMem (Ne.symm hQ)
  obtain ⟨a', ha', haQ'⟩ := exists_mem_notMem (Ne.symm hQ')
  exact ⟨a, haQ, a', haQ', fun y hy => smul_upA_mem hx ha (hle hy), fun y hy =>
    (le_sup_right : (conjPrime₂ P).asIdeal • A ≤ _) (Submodule.smul_mem_smul ha' (hNA hy))⟩
theorem exists_inv_unif (P : HeightOneSpectrum (𝓞 E)) {q : 𝓞 E} (hq : q ∈ P.asIdeal)
    (hq2 : q ∉ P.asIdeal ^ 2) :
    ∃ a ∈ invIdeal (K := E) P.asIdeal, ∃ r : 𝓞 E, r ∉ P.asIdeal ∧
      algebraMap (𝓞 E) E q * a = algebraMap (𝓞 E) E r := by
  by_contra H
  push Not at H
  apply hq2
  have hkey := neighbourConstruct_key (K := E) (V := E) P.asIdeal P.ne_bot
    (Submodule.map (Algebra.linearMap (𝓞 E) E) P.asIdeal) (algebraMap (𝓞 E) E q) (by
      intro a ha
      obtain ⟨r, hr⟩ := neighbourConstruct_mem_inv.1 ha q hq
      have hr' := H a ha r
      refine ⟨r, ?_, ?_⟩
      · by_contra hrP
        exact hr' hrP hr.symm
      · rw [Algebra.linearMap_apply, hr, smul_eq_mul, mul_comm])
  rw [← Submodule.map_smul''] at hkey
  obtain ⟨r, hr, hrq⟩ := hkey
  have : r = q := by
    apply RingOfIntegers.ext
    exact hrq
  rw [← this, sq]
  simpa using hr
theorem Deco.Ok.up {d : Deco E n ST SG} (hd : d.Ok) (P : ST) (hP : MoveHyp ST SG P) {q : 𝓞 E}
    (hq : q ∈ P.1.asIdeal) (hq2 : q ∉ P.1.asIdeal ^ 2) {x : Sp E n} (hx : x ∈ d.N)
    (hfx : d.f P x = 1) : (d.up P q x).Ok := by
  classical
  obtain ⟨h1, h2, h3, h4, h5⟩ := upN_spec hd.lat hd.uni P.1 hP.ne hx
  have hloc : ∀ y ∈ localization₂ P.1.asIdeal (upN P.1.asIdeal d.N x), q • y ∈ d.at P.1 := by
    intro y hy
    obtain ⟨s, hs, hsy⟩ := (mem_locP _ _ _).1 hy
    refine (mem_locP _ _ _).2 ⟨s, hs, ?_⟩
    rw [smul_comm]
    exact smul_upA_mem hx hq (h4 hsy)
  refine hd.repl P h1 h2 (fun Q hQ => h3 Q.1 (fun h => hQ (Subtype.ext h)) (hP.st Q))
    (fun w => h3 w.1 (hP.sg w).1 (hP.sg w).2) ?_ ?_ ?_ ?_
  · intro y hy z hz
    rw [if_pos hy, if_pos hz, if_pos (Submodule.add_mem _ hy hz), smul_add]
    exact hd.f_add P _ (hloc y hy) _ (hloc z hz)
  · intro a y hy
    rw [if_pos hy, if_pos (Submodule.smul_mem _ a hy), smul_comm]
    exact hd.f_smul P a _ (hloc y hy)
  · intro y hy
    rw [if_neg hy]
  · obtain ⟨a, ha, r, hr, har⟩ := exists_inv_unif P.1 hq hq2
    obtain ⟨e, he, e', he', hee⟩ := exists_coprime hP.ne
    have hax : a • x ∈ upA P.1.asIdeal d.N x :=
      (le_sup_right : _ ≤ upA P.1.asIdeal d.N x) (Submodule.subset_span ⟨a, ha, rfl⟩)
    have hy : e • (a • x) ∈ upN P.1.asIdeal d.N x := h5 (Submodule.smul_mem_smul he hax)
    refine ⟨e • (a • x), hy, ?_⟩
    rw [if_pos (le_locP _ _ hy)]
    have e1 : q • e • a • x = (e * r) • x := by
      rw [smul_comm q e, ← algebraMap_smul E q (a • x), smul_smul, har, algebraMap_smul, mul_smul]
    rw [e1, hd.f_smul P _ x (le_locP _ _ hx), hfx, mul_one]
    apply mk_ne_zero
    intro hm
    rcases P.1.isPrime.mem_or_mem hm with h | h
    · apply one_notMem P.1
      rw [← hee]
      exact Ideal.add_mem _ h he'
    · exact hr h
end Up
section Til
variable {E : Type} [Field E] [NumberField E] [StarRing E] {n : ℕ}
  {ST SG : Finset (HeightOneSpectrum (𝓞 E))}
@[simp] theorem incl_castSucc (y : Sp E n) (i : Fin n) : incl E n y i.castSucc = y i := by
  simp [incl]
@[simp] theorem incl_last (y : Sp E n) : incl E n y (Fin.last n) = 0 := by
  simp [incl]
@[simp] theorem initL_apply (x : Sp E (n + 1)) (i : Fin n) : initL E n x i = x i.castSucc := rfl
@[simp] theorem initL_incl (y : Sp E n) : initL E n (incl E n y) = y := by
  funext i
  rw [initL_apply, incl_castSucc]
@[simp] theorem eLast_last : eLast E n (Fin.last n) = 1 := by
  simp [eLast]
@[simp] theorem eLast_castSucc (i : Fin n) : eLast E n i.castSucc = 0 := by
  simp [eLast, Pi.single_apply, Fin.castSucc_ne_last]
@[simp] theorem initL_eLast : initL E n (eLast E n) = 0 := by
  funext i
  simp
theorem sp_decomp (x : Sp E (n + 1)) :
    x = incl E n (initL E n x) + x (Fin.last n) • eLast E n := by
  funext i
  induction i using Fin.lastCases <;> simp
theorem initL_osmul (s : 𝓞 E) (x : Sp E (n + 1)) : initL E n (s • x) = s • initL E n x := rfl
theorem hStd_succ (x y : Sp E (n + 1)) : hStd E (n + 1) x y =
    hStd E n (initL E n x) (initL E n y) + star (x (Fin.last n)) * y (Fin.last n) := by
  simp [hStd, Fin.sum_univ_castSucc]
theorem hermStd_lastVector_apply (pi : 𝓞 E) (x : Sp E (n + 1)) :
    hStd E (n + 1) (z0 E n (algebraMap (𝓞 E) E pi)) x =
      algebraMap (𝓞 E) E (cO E pi) * x (Fin.last n) := by
  simp [hStd, z0, Fin.sum_univ_castSucc, algebraMap_cO, Algebra.smul_def]
theorem mem_tilN (N : Submodule (𝓞 E) (Sp E n)) (x : Sp E (n + 1)) :
    x ∈ tilN N ↔ initL E n x ∈ N ∧ ∃ r : 𝓞 E, algebraMap (𝓞 E) E r = x (Fin.last n) := by
  unfold tilN
  constructor
  · intro hx
    obtain ⟨y, hy, z, hz, rfl⟩ := Submodule.mem_sup.mp hx
    obtain ⟨y', hy', rfl⟩ := Submodule.mem_map.mp hy
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hz
    refine ⟨?_, c, ?_⟩
    · simpa [initL_osmul] using hy'
    · simp [Algebra.smul_def]
  · rintro ⟨hN, r, hr⟩
    rw [sp_decomp x, ← hr, algebraMap_smul]
    exact Submodule.add_mem_sup (Submodule.mem_map_of_mem hN)
      (Submodule.mem_span_singleton.mpr ⟨r, rfl⟩)
theorem mem_localization_tilN (Q : HeightOneSpectrum (𝓞 E)) (N : Submodule (𝓞 E) (Sp E n))
    (x : Sp E (n + 1)) :
    x ∈ localization₂ Q.asIdeal (tilN N) ↔ initL E n x ∈ localization₂ Q.asIdeal N ∧ IntAt Q (x (Fin.last n)) := by
  constructor
  · intro hx
    obtain ⟨s, hs, hsx⟩ := (show ∃ s ∈ Q.asIdeal.primeCompl, s • x ∈ tilN N from hx)
    rw [mem_tilN] at hsx
    obtain ⟨h1, r, hr⟩ := hsx
    refine ⟨show ∃ s ∈ Q.asIdeal.primeCompl, s • initL E n x ∈ N from ⟨s, hs, by rwa [← initL_osmul]⟩,
      r, s, Ideal.mem_primeCompl_iff.mp hs, ?_⟩
    rw [hr, Pi.smul_apply, Algebra.smul_def]
  · rintro ⟨hx1, r, t, ht, hr⟩
    obtain ⟨s, hs, hsx⟩ := (show ∃ s ∈ Q.asIdeal.primeCompl, s • initL E n x ∈ N from hx1)
    show ∃ s ∈ Q.asIdeal.primeCompl, s • x ∈ tilN N
    refine ⟨s * t, Q.asIdeal.primeCompl.mul_mem hs (Ideal.mem_primeCompl_iff.mpr ht), ?_⟩
    rw [mem_tilN]
    refine ⟨?_, s * r, ?_⟩
    · rw [initL_osmul, mul_comm, mul_smul]
      exact Submodule.smul_mem _ t hsx
    · rw [Pi.smul_apply, Algebra.smul_def, map_mul, map_mul, mul_assoc, hr]
theorem tilN_lattice {N : Submodule (𝓞 E) (Sp E n)} (hN : Submodule.IsLattice E N) :
    Submodule.IsLattice E (tilN N) := by
  refine ⟨(hN.fg.map _).sup (Submodule.fg_span_singleton _), ?_⟩
  rw [eq_top_iff]
  intro x _
  rw [sp_decomp x]
  refine Submodule.add_mem _ ?_ (Submodule.smul_mem _ _ (Submodule.subset_span
    ((le_sup_right : _ ≤ tilN N) (Submodule.mem_span_singleton_self _))))
  have h1 : Submodule.map (incl E n) ⊤ ≤ Submodule.span E (tilN N : Set (Sp E (n + 1))) := by
    rw [← hN.span_eq_top, Submodule.map_span]
    apply Submodule.span_mono
    rintro _ ⟨y, hy, rfl⟩
    exact (le_sup_left : _ ≤ tilN N) (Submodule.mem_map_of_mem hy)
  exact h1 (Submodule.mem_map_of_mem Submodule.mem_top)
theorem tilN_unimodular {N : Submodule (𝓞 E) (Sp E n)} (hN : IsUnimodular (hStd E n) N) :
    IsUnimodular (hStd E (n + 1)) (tilN N) := by
  have hN' : dual (hStd E n) N = N := hN
  show dual (hStd E (n + 1)) (tilN N) = tilN N
  ext y
  rw [mem_dual_lemma_2 (tilN N) y, mem_tilN N y]
  constructor
  · intro h
    refine ⟨?_, ?_⟩
    · rw [← hN', mem_dual_lemma_2]
      intro u hu
      have h1 := h (incl E n u) ((mem_tilN N _).mpr
        ⟨by rwa [initL_incl], 0, by rw [incl_last, map_zero]⟩)
      rwa [hStd_succ, initL_incl, incl_last, star_zero, zero_mul, add_zero] at h1
    · have h1 := h (eLast E n) ((mem_tilN N _).mpr
        ⟨by rw [initL_eLast]; exact Submodule.zero_mem _, 1, by rw [eLast_last, map_one]⟩)
      rw [hStd_succ, initL_eLast, map_zero, LinearMap.zero_apply, zero_add, eLast_last, star_one,
        one_mul] at h1
      exact Submodule.mem_one.mp h1
  · rintro ⟨h1, r, hr⟩ x hx
    rw [← hN'] at h1
    obtain ⟨hx1, c, hc⟩ := (mem_tilN N x).mp hx
    rw [hStd_succ, ← hr, ← hc]
    refine Submodule.add_mem _ ((mem_dual_lemma_2 N _).mp h1 _ hx1) ?_
    exact Submodule.mem_one.mpr ⟨cO E c * r, by rw [map_mul, algebraMap_cO]⟩
theorem IntAt.div_of_notMem {Q : HeightOneSpectrum (𝓞 E)} {a : E} (ha : IntAt Q a) {pi : 𝓞 E}
    (hpi : pi ∉ Q.asIdeal) : IntAt Q (a / algebraMap (𝓞 E) E pi) := by
  obtain ⟨r, s, hs, h⟩ := ha
  have hpi0 : algebraMap (𝓞 E) E pi ≠ 0 := by
    intro h0
    apply hpi
    have hz : pi = 0 := by
      apply IsFractionRing.injective (𝓞 E) E
      rw [h0, map_zero]
    rw [hz]
    exact Submodule.zero_mem _
  refine ⟨r, s * pi, ?_, ?_⟩
  · exact fun hmem => (Q.isPrime.mem_or_mem hmem).elim hs hpi
  · have e : algebraMap (𝓞 E) E pi * (a / algebraMap (𝓞 E) E pi) = a := by
      field_simp
    rw [map_mul, mul_assoc, e, h]
theorem Deco.Ok.til {d : Deco E n ∅ SG} (hd : d.Ok) {pi : 𝓞 E}
    (hT : ∀ P : ST, cO E pi ∉ P.1.asIdeal) (hG : ∀ w : SG, pi ∉ w.1.asIdeal) :
    (d.til (ST := ST) pi).Ok where
  lat := tilN_lattice hd.lat
  uni := tilN_unimodular hd.uni
  f_add P x hx y hy := by
    replace hx : x ∈ localization₂ P.1.asIdeal (tilN d.N) := hx
    replace hy : y ∈ localization₂ P.1.asIdeal (tilN d.N) := hy
    simp only [Deco.til]
    rw [if_pos hx, if_pos hy, if_pos (Submodule.add_mem _ hx hy), map_add]
    rw [hermStd_lastVector_apply, hermStd_lastVector_apply]
    exact reduction_add ((IntAt.coe _ _).mul ((mem_localization_tilN _ _ _).1 hx).2)
      ((IntAt.coe _ _).mul ((mem_localization_tilN _ _ _).1 hy).2)
  f_smul P a x hx := by
    replace hx : x ∈ localization₂ P.1.asIdeal (tilN d.N) := hx
    simp only [Deco.til]
    rw [if_pos hx, if_pos (Submodule.smul_mem _ a hx), LinearMap.map_smul_of_tower, hermStd_lastVector_apply]
    exact redP_osmul a ((IntAt.coe _ _).mul ((mem_localization_tilN _ _ _).1 hx).2)
  f_off P x hx := by
    replace hx : x ∉ localization₂ P.1.asIdeal (tilN d.N) := hx
    simp only [Deco.til]
    rw [if_neg hx]
  f_ne P := by
    have h1 : eLast E n ∈ tilN d.N := (mem_tilN _ _).2 ⟨by simp, 1, by simp⟩
    refine ⟨_, h1, ?_⟩
    simp only [Deco.til]
    rw [if_pos (le_locP _ _ h1), hermStd_lastVector_apply, eLast_last, mul_one, reduction_coe]
    exact mk_ne_zero (hT P)
  be_add w x hx y hy := by
    replace hx : x ∈ localization₂ w.1.asIdeal (tilN d.N) := hx
    replace hy : y ∈ localization₂ w.1.asIdeal (tilN d.N) := hy
    simp only [Deco.til]
    rw [if_pos hx, if_pos hy, if_pos (Submodule.add_mem _ hx hy)]
    obtain ⟨hx1, hx2⟩ := (mem_localization_tilN _ _ _).1 hx
    obtain ⟨hy1, hy2⟩ := (mem_localization_tilN _ _ _).1 hy
    funext i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simp only [Fin.snoc_last, Pi.add_apply, add_div]
      exact reduction_add (hx2.div_of_notMem (hG w)) (hy2.div_of_notMem (hG w))
    · simp only [Fin.snoc_castSucc, Pi.add_apply, map_add]
      rw [hd.be_add w _ hx1 _ hy1]
      rfl
  be_smul w a x hx := by
    replace hx : x ∈ localization₂ w.1.asIdeal (tilN d.N) := hx
    simp only [Deco.til]
    rw [if_pos hx, if_pos (Submodule.smul_mem _ a hx)]
    obtain ⟨hx1, hx2⟩ := (mem_localization_tilN _ _ _).1 hx
    funext i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simp only [Fin.snoc_last, Pi.smul_apply, smul_eq_mul]
      rw [smul_div_assoc]
      exact redP_osmul a (hx2.div_of_notMem (hG w))
    · simp only [Fin.snoc_castSucc, Pi.smul_apply, smul_eq_mul]
      rw [initL_osmul, hd.be_smul w a _ hx1]
      rfl
  be_off w x hx := by
    replace hx : x ∉ localization₂ w.1.asIdeal (tilN d.N) := hx
    simp only [Deco.til]
    rw [if_neg hx]
  be_surj w c := by
    obtain ⟨y, hy, hc⟩ := hd.be_surj w (fun i => c i.castSucc)
    obtain ⟨r, hr⟩ := Ideal.Quotient.mk_surjective (c (Fin.last n))
    have h0 : algebraMap (𝓞 E) E pi ≠ 0 := by
      rw [Ne, FaithfulSMul.algebraMap_eq_zero_iff]
      rintro rfl
      exact hG w (Ideal.zero_mem _)
    have h1 : incl E n y + (r * pi) • eLast E n ∈ tilN d.N :=
      (mem_tilN _ _).2 ⟨by rw [map_add, initL_osmul]; simpa using hy, r * pi, by
        simp [Algebra.smul_def]⟩
    refine ⟨_, h1, ?_⟩
    simp only [Deco.til]
    rw [if_pos (le_locP _ _ h1)]
    funext i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simp only [Fin.snoc_last]
      have e : (incl E n y + (r * pi) • eLast E n) (Fin.last n) / algebraMap (𝓞 E) E pi =
          algebraMap (𝓞 E) E r := by
        simp [Algebra.smul_def, h0]
      rw [e, reduction_coe, hr]
    · simp only [Fin.snoc_castSucc]
      have e : initL E n (incl E n y + (r * pi) • eLast E n) = y := by
        rw [map_add, initL_osmul]; simp
      rw [e, hc]
  be_ker w x hx h0 := by
    replace hx : x ∈ tilN d.N := hx
    simp only [Deco.til] at h0
    rw [if_pos (le_locP _ _ hx)] at h0
    obtain ⟨h1, r, hr⟩ := (mem_tilN _ _).1 hx
    have hpi0 : algebraMap (𝓞 E) E pi ≠ 0 := by
      rw [Ne, FaithfulSMul.algebraMap_eq_zero_iff]
      rintro rfl
      exact hG w (Ideal.zero_mem _)
    have e1 : d.be w (initL E n x) = 0 := by
      funext j
      have := congrFun h0 j.castSucc
      simpa only [Fin.snoc_castSucc, Pi.zero_apply] using this
    have e2 : redP w.1 (x (Fin.last n) / algebraMap (𝓞 E) E pi) = 0 := by
      have := congrFun h0 (Fin.last n)
      simpa only [Fin.snoc_last, Pi.zero_apply] using this
    have hr' : r ∈ w.1.asIdeal := by
      have := reduction_spec w.1 (a := x (Fin.last n) / algebraMap (𝓞 E) E pi) (r := r) (hG w) (by
        rw [hr]; field_simp)
      rw [e2, mul_zero] at this
      exact Ideal.Quotient.eq_zero_iff_mem.1 this.symm
    have h2 := hd.be_ker w _ h1 e1
    change x ∈ w.1.asIdeal • tilN d.N
    rw [sp_decomp x, ← hr, algebraMap_smul]
    refine Submodule.add_mem _ ?_ (Submodule.smul_mem_smul hr'
      ((le_sup_right : _ ≤ tilN d.N) (Submodule.mem_span_singleton_self _)))
    have h3 : (w.1.asIdeal • d.N).map ((incl E n).restrictScalars (𝓞 E)) ≤
        w.1.asIdeal • tilN d.N := by
      rw [Submodule.map_smul'']
      exact Submodule.smul_mono le_rfl le_sup_left
    exact h3 (Submodule.mem_map_of_mem h2)
end Til
section LLsh
variable {E : Type} [Field E] [NumberField E] [StarRing E] {n : ℕ}
  {ST SG : Finset (HeightOneSpectrum (𝓞 E))}
end LLsh
section Equivariance
variable {E : Type} [Field E] [NumberField E] [StarRing E] {n : ℕ}
  {ST SG : Finset (HeightOneSpectrum (𝓞 E))}
theorem gmap_sup (g : Sp E n ≃ₗ[E] Sp E n) (A B : Submodule (𝓞 E) (Sp E n)) :
    gmap g (A ⊔ B) = gmap g A ⊔ gmap g B := Submodule.map_sup A B _
theorem gmap_smul (g : Sp E n ≃ₗ[E] Sp E n) (I : Ideal (𝓞 E)) (A : Submodule (𝓞 E) (Sp E n)) :
    gmap g (I • A) = I • gmap g A := by
  simp only [gmap, Submodule.map_smul'']
theorem upA_gmap (g : Sp E n ≃ₗ[E] Sp E n) (P : Ideal (𝓞 E)) (N : Submodule (𝓞 E) (Sp E n))
    (x : Sp E n) : upA P (gmap g N) (g x) = gmap g (upA P N x) := by
  unfold upA
  rw [gmap_sup]
  congr 1
  unfold gmap
  rw [Submodule.map_span]
  congr 1
  ext z
  simp only [Set.mem_setOf_eq, Set.mem_image, LinearMap.restrictScalars_apply, LinearEquiv.coe_coe]
  constructor
  · rintro ⟨a, ha, rfl⟩
    exact ⟨a • x, ⟨a, ha, rfl⟩, map_smul g a x⟩
  · rintro ⟨y, ⟨a, ha, rfl⟩, rfl⟩
    exact ⟨a, ha, map_smul g a x⟩
theorem dual_gmap_lemma_3 {g : Sp E n ≃ₗ[E] Sp E n} (hg : g ∈ UF E n)
    (L : Submodule (𝓞 E) (Sp E n)) :
    dual (hStd E n) (gmap g L) = gmap g (dual (hStd E n) L) := by
  have hg' : ∀ x y, hStd E n (g x) (g y) = hStd E n x y := hg
  ext y
  rw [mem_dual_lemma_2]
  simp only [gmap, Submodule.mem_map, LinearMap.restrictScalars_apply, LinearEquiv.coe_coe]
  constructor
  · intro h
    refine ⟨g.symm y, ?_, by simp⟩
    rw [mem_dual_lemma_2]
    intro x hx
    have h1 := h (g x) ⟨x, hx, rfl⟩
    rwa [← hg' x (g.symm y), LinearEquiv.apply_symm_apply]
  · rintro ⟨z, hz, rfl⟩ x ⟨x', hx', rfl⟩
    rw [hg']
    exact (mem_dual_lemma_2 L z).mp hz x' hx'
theorem upN_gmap {g : Sp E n ≃ₗ[E] Sp E n} (hg : g ∈ UF E n) (P : Ideal (𝓞 E))
    (N : Submodule (𝓞 E) (Sp E n)) (x : Sp E n) :
    upN P (gmap g N) (g x) = gmap g (upN P N x) := by
  unfold upN
  rw [upA_gmap, dual_gmap_lemma_3 hg, gmap_sup, gmap_smul]
theorem localization_gmap_eq_gmap_localization (g : Sp E n ≃ₗ[E] Sp E n) (Q : HeightOneSpectrum (𝓞 E))
    (L : Submodule (𝓞 E) (Sp E n)) :
    localization₂ Q.asIdeal (gmap g L) = gmap g (localization₂ Q.asIdeal L) := by
  have hsm : ∀ (s : 𝓞 E) (v : Sp E n), g.symm (s • v) = s • g.symm v := fun s v =>
    ((g.symm : Sp E n →ₗ[E] Sp E n).restrictScalars (𝓞 E)).map_smul s v
  ext x
  constructor
  · intro hx
    obtain ⟨s, hs, hsx⟩ := (show ∃ s ∈ Q.asIdeal.primeCompl, s • x ∈ gmap g L from hx)
    obtain ⟨y, hy, hyx⟩ := Submodule.mem_map.mp hsx
    refine Submodule.mem_map.mpr ⟨g.symm x,
      show ∃ s ∈ Q.asIdeal.primeCompl, s • g.symm x ∈ L from ⟨s, hs, ?_⟩, by simp⟩
    rw [← hsm, ← hyx]
    simpa using hy
  · intro hx
    obtain ⟨y, hy, rfl⟩ := Submodule.mem_map.mp hx
    obtain ⟨s, hs, hsy⟩ := (show ∃ s ∈ Q.asIdeal.primeCompl, s • y ∈ L from hy)
    show ∃ s ∈ Q.asIdeal.primeCompl, s • ((g : Sp E n →ₗ[E] Sp E n).restrictScalars (𝓞 E)) y ∈ gmap g L
    exact ⟨s, hs, Submodule.mem_map.mpr ⟨s • y, hsy,
      ((g : Sp E n →ₗ[E] Sp E n).restrictScalars (𝓞 E)).map_smul s y⟩⟩
theorem up_f_lemma_5 (d : Deco E n ST SG) (P : ST) (q : 𝓞 E) (x y : Sp E n) :
    (d.up P q x).f P y = open Classical in
      if y ∈ localization₂ P.1.asIdeal (upN P.1.asIdeal d.N x) then d.f P (q • y) else 0 := by
  simp [Deco.up]
theorem up_f_ne_lemma_6 (d : Deco E n ST SG) (P : ST) (q : 𝓞 E) (x : Sp E n) {Q : ST}
    (hQ : Q ≠ P) : (d.up P q x).f Q = d.f Q := by
  simp [Deco.up, hQ]
theorem Deco.up_act (d : Deco E n ST SG) {g : Sp E n ≃ₗ[E] Sp E n} (hg : g ∈ UF E n)
    (h : GLG E n SG) (P : ST) (q : 𝓞 E) (x : Sp E n) :
    (d.act g h).up P q (g x) = (d.up P q x).act g h := by
  have hsm : ∀ (s : 𝓞 E) (v : Sp E n), g.symm (s • v) = s • g.symm v := fun s v =>
    ((g.symm : Sp E n →ₗ[E] Sp E n).restrictScalars (𝓞 E)).map_smul s v
  have mg : ∀ (L : Submodule (𝓞 E) (Sp E n)) (v : Sp E n), v ∈ gmap g L ↔ g.symm v ∈ L := by
    intro L v
    simp only [gmap, Submodule.mem_map, LinearMap.restrictScalars_apply, LinearEquiv.coe_coe]
    constructor
    · rintro ⟨w, hw, rfl⟩
      simpa using hw
    · intro hv
      exact ⟨g.symm v, hv, by simp⟩
  have e1 : (d.act g h).N = gmap g d.N := rfl
  apply Deco.ext
  · show upN P.1.asIdeal (gmap g d.N) (g x) = gmap g (upN P.1.asIdeal d.N x)
    exact upN_gmap hg _ _ _
  · funext Q y
    by_cases hQ : Q = P
    · subst hQ
      change _ = (d.up Q q x).f Q (g.symm y)
      rw [up_f_lemma_5, up_f_lemma_5]
      have hm' : y ∈ localization₂ Q.1.asIdeal (upN Q.1.asIdeal (d.act g h).N (g x)) ↔
          g.symm y ∈ localization₂ Q.1.asIdeal (upN Q.1.asIdeal d.N x) := by
        rw [e1, upN_gmap hg, localization_gmap_eq_gmap_localization, mg]
      by_cases hm : g.symm y ∈ localization₂ Q.1.asIdeal (upN Q.1.asIdeal d.N x)
      · rw [if_pos (hm'.mpr hm), if_pos hm]
        change d.f Q (g.symm (q • y)) = _
        rw [hsm]
      · rw [if_neg (fun h' => hm (hm'.mp h')), if_neg hm]
    · change _ = (d.up P q x).f Q (g.symm y)
      rw [up_f_ne_lemma_6 _ _ _ _ hQ, up_f_ne_lemma_6 _ _ _ _ hQ]
      rfl
  · rfl
theorem Deco.IsUp.act {P : ST} {q : 𝓞 E} {d d' : Deco E n ST SG} (hdd : Deco.IsUp P q d d')
    {g : Sp E n ≃ₗ[E] Sp E n} (hg : g ∈ UF E n) (h : GLG E n SG) :
    Deco.IsUp P q (d.act g h) (d'.act g h) := by
  obtain ⟨x, hx, hfx, rfl⟩ := hdd
  refine ⟨g x, Submodule.mem_map.mpr ⟨x, hx, rfl⟩, ?_, (Deco.up_act d hg h P q x).symm⟩
  show d.f P (g.symm (g x)) = 1
  rw [LinearEquiv.symm_apply_apply, hfx]
theorem Deco.kerAt_act (d : Deco E n ST SG) (g : Sp E n ≃ₗ[E] Sp E n) (h : GLG E n SG) (P : ST) :
    (d.act g h).kerAt P = gmap g (d.kerAt P) := by
  show Submodule.span (𝓞 E) {x | x ∈ gmap g d.N ∧ d.f P (g.symm x) = 0} =
    (Submodule.span (𝓞 E) {x | x ∈ d.N ∧ d.f P x = 0}).map
      ((g : Sp E n →ₗ[E] Sp E n).restrictScalars (𝓞 E))
  rw [Submodule.map_span]
  congr 1
  ext x
  simp only [gmap, Submodule.mem_map, Set.mem_setOf_eq, Set.mem_image,
    LinearMap.restrictScalars_apply, LinearEquiv.coe_coe]
  constructor
  · rintro ⟨⟨y, hy, rfl⟩, hf⟩
    exact ⟨y, ⟨hy, by simpa using hf⟩, rfl⟩
  · rintro ⟨y, ⟨hy, hf⟩, rfl⟩
    exact ⟨⟨y, hy, rfl⟩, by simpa using hf⟩
theorem Deco.dnN_act (d : Deco E n ST SG) {g : Sp E n ≃ₗ[E] Sp E n} (hg : g ∈ UF E n)
    (h : GLG E n SG) (P : ST) : (d.act g h).dnN P = gmap g (d.dnN P) := by
  unfold Deco.dnN
  rw [Deco.kerAt_act, gmap_sup, gmap_smul, dual_gmap_lemma_3 hg]
theorem Deco.dn_act (d : Deco E n ST SG) {g : Sp E n ≃ₗ[E] Sp E n} (hg : g ∈ UF E n)
    (h : GLG E n SG) (P : ST) (f' : Sp E n → 𝓞 E ⧸ P.1.asIdeal) :
    (d.act g h).dn P (fun y => f' (g.symm y)) = (d.dn P f').act g h := by
  apply Deco.ext
  · exact Deco.dnN_act d hg h P
  · funext Q y
    by_cases hQ : Q = P
    · subst hQ
      simp [Deco.dn, Deco.act]
    · simp [Deco.dn, Deco.act, hQ]
  · rfl
theorem Deco.IsDn.act {P : ST} {q : 𝓞 E} {d d' : Deco E n ST SG} (hdd : Deco.IsDn P q d d')
    {g : Sp E n ≃ₗ[E] Sp E n} (hg : g ∈ UF E n) (h : GLG E n SG) :
    Deco.IsDn P q (d.act g h) (d'.act g h) := by
  have hsm : ∀ (s : 𝓞 E) (v : Sp E n), g.symm (s • v) = s • g.symm v := fun s v =>
    ((g.symm : Sp E n →ₗ[E] Sp E n).restrictScalars (𝓞 E)).map_smul s v
  obtain ⟨h1, h2⟩ := hdd
  refine ⟨?_, ?_⟩
  · conv_lhs => rw [h1]
    exact (Deco.dn_act d hg h P (d'.f P)).symm
  · intro e he hfe
    obtain ⟨y, hy, rfl⟩ := Submodule.mem_map.mp he
    have hfe' : d.f P y = 1 := by
      have h3 := hfe
      simp only [Deco.act, LinearMap.restrictScalars_apply, LinearEquiv.coe_coe,
        LinearEquiv.symm_apply_apply] at h3
      exact h3
    show d'.f P (g.symm (q • g y)) = 1
    rw [hsm, LinearEquiv.symm_apply_apply]
    exact h2 y hy hfe'
end Equivariance
section Adjoint
variable {E : Type} [Field E] [NumberField E] [StarRing E] {n : ℕ}
  {ST SG : Finset (HeightOneSpectrum (𝓞 E))}
end Adjoint
section UpIndex
variable {E : Type} [Field E] [NumberField E] [StarRing E] {n : ℕ}
  {ST SG : Finset (HeightOneSpectrum (𝓞 E))}
end UpIndex
section TilL
variable {E : Type} [Field E] [NumberField E] [StarRing E] {n : ℕ}
  {ST SG : Finset (HeightOneSpectrum (𝓞 E))}
end TilL
section AtBase
variable {X : Fields} {Pr : Primes X}
end AtBase
section TilEquiv
variable {E : Type} [Field E] [NumberField E] [StarRing E] {n : ℕ}
  {ST SG : Finset (HeightOneSpectrum (𝓞 E))}
theorem sp_ext {x y : Sp E (n + 1)} (h1 : initL E n x = initL E n y)
    (h2 : x (Fin.last n) = y (Fin.last n)) : x = y := by
  funext i
  induction i using Fin.lastCases with
  | last => exact h2
  | cast j => exact congrFun h1 j
def extL (g : Sp E n →ₗ[E] Sp E n) : Sp E (n + 1) →ₗ[E] Sp E (n + 1) :=
  (incl E n).comp (g.comp (initL E n)) + (LinearMap.proj (Fin.last n)).smulRight (eLast E n)
@[simp] theorem initL_extL (g : Sp E n →ₗ[E] Sp E n) (x : Sp E (n + 1)) :
    initL E n (extL g x) = g (initL E n x) := by
  simp [extL]
@[simp] theorem extL_last (g : Sp E n →ₗ[E] Sp E n) (x : Sp E (n + 1)) :
    extL g x (Fin.last n) = x (Fin.last n) := by
  simp [extL]
def extE (g : Sp E n ≃ₗ[E] Sp E n) : Sp E (n + 1) ≃ₗ[E] Sp E (n + 1) :=
  LinearEquiv.ofLinearMap (extL (g : Sp E n →ₗ[E] Sp E n)) (extL (g.symm : Sp E n →ₗ[E] Sp E n))
    (by ext1 i; apply LinearMap.ext; intro c; apply sp_ext <;> simp)
    (by ext1 i; apply LinearMap.ext; intro c; apply sp_ext <;> simp)
@[simp] theorem initL_extE (g : Sp E n ≃ₗ[E] Sp E n) (x : Sp E (n + 1)) :
    initL E n (extE g x) = g (initL E n x) := initL_extL (g : Sp E n →ₗ[E] Sp E n) x
@[simp] theorem extE_last (g : Sp E n ≃ₗ[E] Sp E n) (x : Sp E (n + 1)) :
    extE g x (Fin.last n) = x (Fin.last n) := extL_last (g : Sp E n →ₗ[E] Sp E n) x
@[simp] theorem initL_extE_symm (g : Sp E n ≃ₗ[E] Sp E n) (x : Sp E (n + 1)) :
    initL E n ((extE g).symm x) = g.symm (initL E n x) := initL_extL (g.symm : Sp E n →ₗ[E] Sp E n) x
@[simp] theorem extE_symm_last (g : Sp E n ≃ₗ[E] Sp E n) (x : Sp E (n + 1)) :
    (extE g).symm x (Fin.last n) = x (Fin.last n) := extL_last (g.symm : Sp E n →ₗ[E] Sp E n) x
theorem extE_mem_UF {g : Sp E n ≃ₗ[E] Sp E n} (hg : g ∈ UF E n) : extE g ∈ UF E (n + 1) := by
  show ∀ x y, hStd E (n + 1) (extE g x) (extE g y) = hStd E (n + 1) x y
  intro x y
  rw [hStd_succ, hStd_succ, initL_extE, initL_extE, extE_last, extE_last,
    show hStd E n (g (initL E n x)) (g (initL E n y)) = hStd E n (initL E n x) (initL E n y) from hg _ _]
def extU : UF E n →* UF E (n + 1) where
  toFun g := ⟨extE g.1, extE_mem_UF g.2⟩
  map_one' := by
    apply Subtype.ext
    apply LinearEquiv.ext
    intro x
    apply sp_ext
    · exact initL_extE _ x
    · exact extE_last _ x
  map_mul' a b := by
    apply Subtype.ext
    apply LinearEquiv.ext
    intro x
    apply sp_ext
    · change initL E n (extE (a.1 * b.1) x) = initL E n (extE a.1 (extE b.1 x))
      simp only [initL_extE]
      rfl
    · change extE (a.1 * b.1) x (Fin.last n) = extE a.1 (extE b.1 x) (Fin.last n)
      simp only [extE_last]
def padM (R : Type) [CommRing R] (n : ℕ) :
    Matrix (Fin n) (Fin n) R →* Matrix (Fin (n + 1)) (Fin (n + 1)) R where
  toFun A := Matrix.of fun i j =>
    Fin.lastCases (motive := fun _ => R) (Fin.lastCases (motive := fun _ => R) 1 (fun _ => 0) j)
      (fun i' => Fin.lastCases (motive := fun _ => R) 0 (fun j' => A i' j') j) i
  map_one' := by
    ext i j
    refine Fin.lastCases ?_ (fun i' => ?_) i <;> refine Fin.lastCases ?_ (fun j' => ?_) j <;>
      simp [Matrix.one_apply, Fin.castSucc_ne_last, (Fin.castSucc_ne_last _).symm]
  map_mul' A B := by
    ext i j
    refine Fin.lastCases ?_ (fun i' => ?_) i <;> refine Fin.lastCases ?_ (fun j' => ?_) j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_castSucc]
def extG : GLG E n SG →* GLG E (n + 1) SG :=
  MonoidHom.pi fun w => (Units.map (padM (𝓞 E ⧸ w.1.asIdeal) n)).comp (Pi.evalMonoidHom _ w)
end TilEquiv
section Index
variable {E : Type} [Field E] [NumberField E] [StarRing E] {n : ℕ}
  {ST SG : Finset (HeightOneSpectrum (𝓞 E))}
theorem quot_smul_def (P : HeightOneSpectrum (𝓞 E)) (a : 𝓞 E) (c : 𝓞 E ⧸ P.asIdeal) :
    a • c = Ideal.Quotient.mk P.asIdeal a * c := by
  rw [Algebra.smul_def, Ideal.Quotient.algebraMap_eq]
def Deco.Ok.fLin {d : Deco E n ST SG} (hd : d.Ok) (P : ST) (M : Submodule (𝓞 E) (Sp E n))
    (hM : M ≤ d.at P.1) : M →ₗ[𝓞 E] (𝓞 E ⧸ P.1.asIdeal) where
  toFun y := d.f P y.1
  map_add' y z := hd.f_add P _ (hM y.2) _ (hM z.2)
  map_smul' a y := by
    rw [RingHom.id_apply, quot_smul_def]
    exact hd.f_smul P a _ (hM y.2)
end Index
section Misc
variable {E : Type} [Field E] [NumberField E] [StarRing E] {n : ℕ}
  {ST SG : Finset (HeightOneSpectrum (𝓞 E))}
def DecoSet.forgetT (d : DecoSet E n ST SG) : DecoSet E n ∅ SG :=
  ⟨{ N := d.1.N, f := fun P => absurd P.2 (Finset.notMem_empty _), be := d.1.be },
    { lat := d.2.lat
      uni := d.2.uni
      f_add := fun P => absurd P.2 (Finset.notMem_empty _)
      f_smul := fun P => absurd P.2 (Finset.notMem_empty _)
      f_off := fun P => absurd P.2 (Finset.notMem_empty _)
      f_ne := fun P => absurd P.2 (Finset.notMem_empty _)
      be_add := d.2.be_add
      be_smul := d.2.be_smul
      be_off := d.2.be_off
      be_surj := d.2.be_surj
      be_ker := d.2.be_ker }⟩
end Misc
section AtBase2
variable {X : Fields} {Pr : Primes X}
end AtBase2
section Bridge
variable {E : Type} [Field E] [NumberField E] [StarRing E] {n : ℕ}
end Bridge
section TilClasses
variable {E : Type} [Field E] [NumberField E] [StarRing E] {n : ℕ}
  {ST SG : Finset (HeightOneSpectrum (𝓞 E))}
end TilClasses
section AtBase3
variable {X : Fields} {Pr : Primes X}
end AtBase3
section DnNonempty
variable {E : Type} [Field E] [NumberField E] [StarRing E] {n : ℕ}
  {ST SG : Finset (HeightOneSpectrum (𝓞 E))}
end DnNonempty
end Formalism.L2.Col


