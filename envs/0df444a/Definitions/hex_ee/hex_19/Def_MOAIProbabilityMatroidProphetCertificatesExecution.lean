-- Prove2me | Definitions.hex_ee.hex_19.Def_MOAIProbabilityMatroidProphetCertificatesExecution
-- name    : MOAIProbabilityMatroidProphetCertificatesExecution
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-12T18:01:08.470391+00:00
-- url     : https://prove2.me/theorems/ee195f6e-409f-5aa4-8355-e52c8600028b
-- title:
--   Matroid prophet module Submission.OAI.Probability.MatroidProphet.Certificates.Execution
-- statement:
--   Module `Submission.OAI.Probability.MatroidProphet.Certificates.Execution` of the one-sample matroid prophet construction (geometric overload decay, trimming, guard accounting) giving the 1/50000 guarantee with 53n+27 fair bits. Definitions and proved lemmas from mvp593/math matroid-prophet (crest package), retargeted to Lean v4.33.1.
-- source:
--   mvp593/math matroid-prophet/crest/package/Submission/OAI/Probability/MatroidProphet/Certificates/Execution.lean (Apache-2.0). Retargeted v4.34.1->v4.33.1 (Basic import fixes, ite/prod renames, measurable_pi_iff, Gluing instance, MixedReset/RecordSignPatterns/ChenChronStreams convert fixes). Target theorem removed from ChenFixedVector for separate stub upload.

import Definitions.hex_5f.hex_fe.Def_MOAIProbabilityMatroidProphetCertificatesBudget

namespace OAI

namespace MatroidProphet

open Finset

variable {α : Type*} [DecidableEq α]

def QueryProgram.run (cert : Finset α → Prop) [DecidablePred cert]
    (S : Finset α) : QueryProgram α → Finset α → ℝ
  | .stop, _ => 0
  | .query e no yes, I => if e ∈ S then yes.run cert S (insert e I) else no.run cert S I
  | .finish rest, I => (if cert I then 1 else 0) + rest.run cert S ∅

lemma QueryProgram.run_congr (cert : Finset α → Prop) [DecidablePred cert]
    (prog : QueryProgram α) (V I S S' : Finset α) (fresh : prog.Fresh V)
    (agree : ∀ e ∈ V, (e ∈ S ↔ e ∈ S')) :
    prog.run cert S I = prog.run cert S' I := by
  induction prog generalizing V I with
  | stop => rfl
  | finish rest ih =>
    simp only [run]
    rw [ih V ∅ fresh agree]
  | query e no yes ihn ihy =>
    rcases fresh with ⟨he, hn, hy⟩
    have ha := agree e he
    have har : ∀ x ∈ V.erase e, (x ∈ S ↔ x ∈ S') :=
      fun x hx => agree x (mem_of_mem_erase hx)
    by_cases h : e ∈ S
    · simp only [run, if_pos h, if_pos (ha.mp h)]
      exact ihy (V.erase e) (insert e I) hy har
    · have h' : e ∉ S' := fun hx => h (ha.mpr hx)
      simp only [run, if_neg h, if_neg h']
      exact ihn (V.erase e) I hn har

lemma QueryProgram.expected_eq_product (cert : Finset α → Prop) [DecidablePred cert]
    (q : α → ℝ) (prog : QueryProgram α) (V I : Finset α) (fresh : prog.Fresh V) :
    bitsExpectation q V (fun S => prog.run cert S I) = prog.expected cert q I := by
  induction prog generalizing V I with
  | stop => simp only [run, expected, bitsExpectation_const]
  | finish rest ih =>
    simp only [run, expected, bitsExpectation_add, bitsExpectation_const]
    rw [ih V ∅ fresh]
  | query e no yes ihn ihy =>
    rcases fresh with ⟨he, hn, hy⟩
    have hsplit := bitsExpectation_insert q (V.erase e) e (notMem_erase e V)
      (fun S => (QueryProgram.query e no yes).run cert S I)
    rw [insert_erase he] at hsplit
    have hno : bitsExpectation q (V.erase e)
        (fun S => (QueryProgram.query e no yes).run cert S I) =
        bitsExpectation q (V.erase e) (fun S => no.run cert S I) := by
      apply bitsExpectation_congr
      intro S hS
      have heS : e ∉ S := fun hx => (notMem_erase e V) (hS hx)
      simp only [run, if_neg heS]
    have hyes : bitsExpectation q (V.erase e)
        (fun S => (QueryProgram.query e no yes).run cert (insert e S) I) =
        bitsExpectation q (V.erase e) (fun S => yes.run cert S (insert e I)) := by
      apply bitsExpectation_congr
      intro S hS
      simp only [run, mem_insert_self, ite_true]
      apply yes.run_congr cert (V.erase e) (insert e I) (insert e S) S hy
      intro x hx
      have hxe : x ≠ e := (mem_erase.1 hx).1
      simp only [mem_insert, hxe, false_or]
    rw [hsplit, hno, hyes, ihn (V.erase e) I hn, ihy (V.erase e) (insert e I) hy]
    rfl

theorem disjoint_query_certificates_product [Fintype α]
    (cert : Finset α → Prop) [DecidablePred cert] (hcert : Monotone cert)
    (q : α → ℝ) (hq0 : ∀ e, 0 ≤ q e) (hq1 : ∀ e, q e ≤ 1)
    (hδ : 0 < bitsFailure cert q univ ∅)
    (prog : QueryProgram α) (fresh : prog.Fresh univ) :
    bitsExpectation q univ (fun S => prog.run cert S ∅) ≤
      Real.log (1 / bitsFailure cert q univ ∅) := by
  rw [prog.expected_eq_product cert q univ ∅ fresh]
  exact disjoint_query_certificates cert hcert q hq0 hq1 hδ prog fresh

end MatroidProphet

end OAI


