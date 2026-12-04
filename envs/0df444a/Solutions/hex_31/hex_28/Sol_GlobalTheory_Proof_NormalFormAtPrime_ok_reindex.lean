-- Prove2me | solution 1 for GlobalTheory.Proof.NormalFormAtPrime.ok_reindex
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T22:40:20.054852+00:00
-- url     : https://prove2.me/submissions/76b3af12-0a4b-409b-98ed-fdc579248b3b

import Mathlib
import Definitions.hex_29.hex_90.Def_Formalism_LocalToGlobal_Columns_FiniteSumNonzeroLargeDepth
import Definitions.hex_a3.hex_5d.Def_Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_SandwichNormalForm
import Definitions.hex_08.hex_ac.Def_Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_NormalFormInclusion
import Definitions.hex_65.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_NormalFormAtPrime
import Theorems.hex_7a.hex_87.Thm_Formalism_TwoAdicCyclotomicDecomposition_AdmissibleUnits_inj


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain
noncomputable section
open GlobalTheory GlobalTheory.Proof GlobalTheory.Proof.NormalFormAtPrime
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Col
variable {X : Fields} {Pr : Primes X} {R : Ranks}
variable (Ch : Chars X Pr R.m) (sel : HeightOneSpectrum (𝓞 X.F) → HeightOneSpectrum (𝓞 X.E)) {S : Set ℕ}
  (mu : Tup X.F X.E X.K S)
variable {Ch sel mu}
namespace GlobalTheory.Proof.NormalFormAtPrime
theorem _root_.solution {cst : LocCst X (rowSG Pr sel mu)} {L L' : ChIdx X Pr R (QE sel (mu : Chr X.F X.E X.K))} {G : ChGlob X R.m}
    {m2 : ℕ} (H : L'.Ok Ch sel mu cst G m2) (e : ∀ j, L.β j ≃ L'.β j) (hG : ∀ j (b : L.β j), L'.levG j (e j b) = L.levG j b) :
    ChIdx.Ok Ch sel mu cst { L with h := fun j b => L'.h j (e j b), levQ := fun j b => L'.levQ j (e j b) } G m2 where
  hm := H.hm
  cst_ok := H.cst_ok
  xiUnitAtPrime := H.xiUnitAtPrime
  weil := H.weil
  muqQ := H.muqQ
  muqG := H.muqG
  mu0G := H.mu0G
  psi0 := H.psi0
  deep := fun A B h1 h2 i hi al be P => H.deep A B h1 h2 i hi (e _ al) (e _ be) P
  zero_uniq := by
    obtain ⟨b, hb⟩ := H.zero_uniq
    exact ⟨(e 0).symm b, fun b' => (e 0).eq_symm_apply.2 (hb _)⟩
  zero_h := fun b P => H.zero_h (e _ b) P
  zero_G := fun b => (hG 0 b).symm.trans (H.zero_G (e _ b))
  zero_Q := fun b => H.zero_Q (e _ b)
  last_uniq := by
    obtain ⟨b, hb⟩ := H.last_uniq
    exact ⟨(e _).symm b, fun b' => (e _).eq_symm_apply.2 (hb _)⟩
  last_h := fun b P => H.last_h (e _ b) P
  nonvan := fun i hi b P => by
    obtain ⟨al, hal⟩ := H.nonvan i hi (e _ b) P
    obtain ⟨al, rfl⟩ := (e i).surjective al
    exact ⟨al, hal⟩
  inj := fun i hi b b' hb => (e _).injective (H.inj i hi (e _ b) (e _ b') hb)
  surj := fun i hi hh h1 h2 h3 => by
    obtain ⟨b, hb⟩ := H.surj i hi hh h1 h2 fun P => (h3 P).elim fun al hal => ⟨e i al, hal⟩
    obtain ⟨b, rfl⟩ := (e (i + 1)).surjective b
    exact ⟨b, hb⟩
  stabG := fun j b P => H.stabG j (e _ b) P
  depthG := H.depthG
  depthQ := H.depthQ
  depthQ' := H.depthQ'
  boundQ := fun j b P => H.boundQ j (e _ b) P
  psiSupp := fun al => H.psiSupp (e _ al)
  psiInv := fun al => H.psiInv (e _ al)
  xiSupp := fun i hi al be => H.xiSupp i hi (e _ al) (e _ be)
  xiInv := fun i hi al be => H.xiInv i hi (e _ al) (e _ be)
  psiSuppX := fun al => H.psiSuppX (e _ al)
  psiInvX := fun al => H.psiInvX (e _ al)
  int := fun j b => H.int j (e _ b)
  grpQ := fun j b => H.grpQ j (e _ b)
  chrQ := fun j b => H.chrQ j (e _ b)
  grpG := fun j b => by
    have := H.grpG j (e _ b)
    rw [hG] at this
    exact this
  chrG := fun j b => by
    have := H.chrG j (e _ b)
    rw [hG] at this
    exact this
end GlobalTheory.Proof.NormalFormAtPrime
