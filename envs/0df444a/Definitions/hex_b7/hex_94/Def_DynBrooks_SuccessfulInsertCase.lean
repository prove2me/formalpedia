-- Prove2me | Definitions.hex_b7.hex_94.Def_DynBrooks_SuccessfulInsertCase
-- name    : DynBrooks_SuccessfulInsertCase
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-09T18:22:53.275063+00:00
-- url     : https://prove2.me/theorems/b7947bc2-a314-5285-8727-9f2698c00564
-- title:
--   The complete ordinary-RAM bank program handles every in-capacity existing-page insertion
-- statement:
--   When a fresh nonzero cell belongs to an already allocated odd directory bucket, the original insertion program runs successfully from its actual entry to its external continuation, has the full new storage representation, preserves every source register, stays inside its code until it exits and uses the required logarithmic time. The theorem covers all admissible bank capacities and word widths.
-- source:
--   End-to-end successful existing-page case of the fixed physical sparse-bank insertion theorem. P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 submission 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf, Appendix A, pp. 56–57 (PDF pp. 58–59), proof of Lemma 3.4.

import Definitions.hex_a2.hex_ea.Def_DynBrooks_PhysicalBankSuccess
import Definitions.hex_a9.hex_20.Def_DynBrooks_InstalledInsertEntry
import Definitions.hex_7c.hex_fe.Def_DynBrooks_StableBankArm

namespace DynBrooks.PhysicalBankChanges

/-- The complete success theorem for the actual insertion program restricted
only by whether the current directory already has its target bucket. -/
def SuccessfulInsertCase (R B : ℕ) (present : Bool) : Prop :=
  ∀ b<B, ∀ (P : Program) (e done w : ℕ) (ω : ℕ → BitVec w) (s : Config w)
    (cells : (ℕ×ℕ) →₀ BitVec w) (st : SharedBankStorage R B w cells s.mem),
    let k := (s.mem 6).toNat
    let v := s.mem 10
    let after := cells.update (b,k) v
    let m := max cells.support.card after.support.card
    1<w → s.pc=e → PackedCodeAt P e (code R B true b e done) → cells (b,k)=0 → v≠0 →
    bankFits (sharedBankGuard R B) w after.support.card → decide (directorySlot k∈st.pages)=present →
    ∃ t : ℕ, 0<t ∧ (run P ω s t).pc=done ∧ Nonempty (SharedBankStorage R B w after (run P ω s t).mem) ∧
      (∀ a<R,(run P ω s t).mem (packedCoreReg a)=s.mem (packedCoreReg a)) ∧
      (∀ u<t,e ≤ (run P ω s u).pc ∧ (run P ω s u).pc<e+(code R B true b e done).length) ∧
      (t : ℝ) ≤ timeFactor R B*((Nat.clog 2 (m+2) : ℝ)+1)

end DynBrooks.PhysicalBankChanges


