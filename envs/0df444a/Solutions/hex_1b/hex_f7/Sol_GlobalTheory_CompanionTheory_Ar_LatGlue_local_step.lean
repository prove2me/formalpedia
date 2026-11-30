-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.LatGlue.local_step
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T10:48:57.395591+00:00
-- url     : https://prove2.me/submissions/c7d132f5-75c7-4fca-8e19-f84aa99df6b2

import Mathlib
import Definitions.hex_4b.hex_c7.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_EtaleLocalizationAtPrimeTensorOfLowHeight
import Definitions.hex_b8.hex_76.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_RegAtIsLocalRingIsFractionRingStalk
import Definitions.hex_98.hex_1c.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_GenMapStalkSpecializes
import Definitions.hex_f8.hex_ef.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_GenMapGermEqGenMapGerm
import Definitions.hex_a5.hex_f0.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LatticeGlueOverPrimes
import Theorems.hex_24.hex_dc.Thm_GlobalTheory_CompanionTheory_Ar_LatGlue_not_inFibre_of_inFibre
import Theorems.hex_e2.hex_85.Thm_GlobalTheory_CompanionTheory_Ar_LatGlue_exists_open_avoid
import Theorems.hex_a0.hex_dd.Thm_GlobalTheory_CompanionTheory_Ar_LatGlue_exists_nat_span_eq

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj GlobalTheory.CompanionTheory.Ar
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.LatGlue
variable {X : Scheme.{0}} {Ω : Type} [Field Ω] {ξ : Spec (CommRingCat.of Ω) ⟶ X}
variable {E : Type} [AddCommGroup E] [Module Ω E]
namespace GlobalTheory.CompanionTheory.Ar.LatGlue
theorem _root_.solution [CharZero Ω] [IsLocallyNoetherian X] (hξ : IsCptGen ξ) (S : Finset ℕ) (L₀ M : Lat ξ E)
    (l r : ℕ) (V : Submodule Ω E) (hS : ∀ l ∈ S, l.Prime) (hl : l ∈ S)
    (H0 : L₀.IsVBOn {q | ∀ l ∈ S, ¬ InFibre ξ l q} r V)
    (Hl : M.IsVBOn {q | ∀ l' : ℕ, l'.Prime → l' ≠ l → ¬ InFibre ξ l' q} r V)
    (hag : ∀ q : Cpt ξ, (∀ l' : ℕ, l'.Prime → ¬ InFibre ξ l' q) → M q = L₀ q)
    (p : Cpt ξ) (hp : InFibre ξ l p) :
    ∃ U : X.Opens, p.1 ∈ U ∧ ∃ b : Fin r → E, Submodule.span Ω (Set.range b) = V ∧
      LinearIndependent Ω b ∧ ∀ q : Cpt ξ, q.1 ∈ U →
        (InFibre ξ l q → M q = Submodule.span (regAt ξ q) (Set.range b)) ∧
        (¬ InFibre ξ l q → (∀ n ∈ S, ¬ InFibre ξ n q) ∧
          L₀ q = Submodule.span (regAt ξ q) (Set.range b)) := by
  classical
  have hlp := hS l hl
  have hT : ∀ q : Cpt ξ, InFibre ξ l q → ∀ l' : ℕ, l'.Prime → l' ≠ l → ¬ InFibre ξ l' q :=
    fun q hq l' hl' hne => not_inFibre_of_inFibre hξ q hlp hl' hne.symm hq
  obtain ⟨U₀, hU₀, b, hbV, hb⟩ := Hl p (hT p hp)
  have hbLI := (hb p (hT p hp) hU₀).1
  obtain ⟨U₁, hU₁, hav⟩ := exists_open_avoid (S.erase l) p fun n hn =>
    hT p hp n (hS n (Finset.mem_of_mem_erase hn)) (Finset.ne_of_mem_erase hn)
  obtain ⟨U₂, hU₂aff, hpU₂, hU₂sub⟩ :=
    exists_isAffineOpen_mem_and_subset (X := X) (U := U₀ ⊓ U₁) (x := p.1) ⟨hU₀, hU₁⟩
  have hsub0 : ∀ {x : X}, x ∈ U₂ → x ∈ U₀ := fun hx => (hU₂sub hx).1
  have hsub1 : ∀ {x : X}, x ∈ U₂ → x ∈ U₁ := fun hx => (hU₂sub hx).2
  have hT0 : ∀ q : Cpt ξ, q.1 ∈ U₂ → ¬ InFibre ξ l q → ∀ n ∈ S, ¬ InFibre ξ n q := by
    intro q hq hql n hn
    by_cases hnl : n = l
    · exact hnl ▸ hql
    · exact hav q (hsub1 hq) n (Finset.mem_erase.2 ⟨hnl, hn⟩)
  let C : Set X := {x | x ∈ U₂ ∧ ∃ q : Cpt ξ, q.1 = x ∧ ¬ InFibre ξ l q}
  have hC : IsCompact C := by
    haveI : IsNoetherianRing Γ(X, U₂) := IsLocallyNoetherian.component_noetherian ⟨U₂, hU₂aff⟩
    have hN : TopologicalSpace.NoetherianSpace (U₂ : Set X) :=
      noetherianSpace_of_isAffineOpen U₂ hU₂aff
    have hcpt := hN.isCompact (Subtype.val ⁻¹' C : Set (U₂ : Set X))
    have := Subtype.isCompact_iff.1 hcpt
    rwa [Subtype.image_preimage_coe, Set.inter_eq_right.2 (fun x hx => hx.1)] at this
  have key : ∀ x ∈ C, ∃ W : X.Opens, x ∈ W ∧ ∃ m : ℕ, m ≠ 0 ∧ ∀ q : Cpt ξ, q.1 ∈ W → ¬ InFibre ξ l q →
      (∀ n : ℕ, n.Prime → n ∣ m → ¬ InFibre ξ n q) →
      L₀ q = Submodule.span (regAt ξ q) (Set.range b) := by
    rintro x ⟨hxU, q₀, rfl, hq₀⟩
    have hq₀T := hT0 q₀ hxU hq₀
    obtain ⟨W₀, hW₀, c, hcV, hc⟩ := H0 q₀ hq₀T
    have hcLI := (hc q₀ hq₀T hW₀).1
    obtain ⟨W, hWaff, hq₀W, hWsub⟩ :=
      exists_isAffineOpen_mem_and_subset (X := X) (U := W₀ ⊓ U₂) (x := q₀.1) ⟨hW₀, hxU⟩
    obtain ⟨m, hm, hmq⟩ := exists_nat_span_eq hξ W hWaff b c hbLI hcLI (hbV.trans hcV.symm)
      (fun q hq hch => by
        have e1 := (hb q (fun l' h _ => hch l' h) (hsub0 (hWsub hq).2)).2
        have e2 := (hc q (fun n hn => hch n (hS n hn)) (hWsub hq).1).2
        rw [← e1, ← e2]
        exact hag q hch)
    refine ⟨W, hq₀W, m, hm, fun q hq hql hqm => ?_⟩
    rw [(hc q (hT0 q (hWsub hq).2 hql) (hWsub hq).1).2, hmq q hq hqm]
  choose! Wf hxW mf hmf hWf using key
  obtain ⟨t, htC, hcov⟩ := hC.elim_nhds_subcover (fun x => (Wf x : Set X))
    (fun x hx => (Wf x).2.mem_nhds (hxW x hx))
  have hm : (∏ x ∈ t, mf x) ≠ 0 := Finset.prod_ne_zero_iff.2 fun x hx => hmf x (htC x hx)
  obtain ⟨U₃, hU₃, hav3⟩ := exists_open_avoid ((∏ x ∈ t, mf x).primeFactors.erase l) p fun n hn =>
    hT p hp n (Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase hn)) (Finset.ne_of_mem_erase hn)
  refine ⟨U₂ ⊓ U₃, ⟨hpU₂, hU₃⟩, b, hbV, hbLI, fun q hq => ⟨fun hql => ?_, fun hql => ⟨hT0 q hq.1 hql, ?_⟩⟩⟩
  · exact (hb q (hT q hql) (hsub0 hq.1)).2
  · have hqC : q.1 ∈ C := ⟨hq.1, q, rfl, hql⟩
    obtain ⟨x, hx, hqx⟩ := Set.mem_iUnion₂.1 (hcov hqC)
    refine hWf x (htC x hx) q hqx hql fun n hn hnd => ?_
    by_cases hnl : n = l
    · exact hnl ▸ hql
    · refine hav3 q hq.2 n (Finset.mem_erase.2 ⟨hnl, Nat.mem_primeFactors.2 ⟨hn, ?_, hm⟩⟩)
      exact hnd.trans (Finset.dvd_prod_of_mem mf hx)
end GlobalTheory.CompanionTheory.Ar.LatGlue
