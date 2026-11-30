-- Prove2me | solution 1 for PvsNP.PortStreamReplay.visit_preserved_by_port_rebasing
-- status  : ACCEPTED   (prove)
-- author  : @Jie Luo
-- created : 2026-11-27T21:53:59.828125+00:00
-- url     : https://prove2.me/submissions/6e904c36-d9e9-4167-8a13-fd420ffd7788

import Definitions.hex_c3.hex_7b.Def_MultiplePortTiledTrace

open PvsNP PvsNP.PortStreamReplay PvsNP.WorkBoundarySplice

set_option autoImplicit false

theorem solution {Port Read Q Γ : Type} [DecidableEq Port]
    {M : Program Port Read Q Γ} {source target : Word Port Read}
    {mask : ℤ → Bool} {owner : Bool} {start finish : Cursor Port Q Γ}
    {reads : List (Port × ℕ)} (oldOrigin newOrigin : Port → ℕ)
    (run : Segment M source mask owner start finish reads)
    (above : ∀ p, oldOrigin p ≤ start.next p)
    (agree : ∀ e ∈ reads, source e.1 e.2 =
      target e.1 (newOrigin e.1 + (e.2 - oldOrigin e.1))) :
    let rebase (c : Cursor Port Q Γ) : Cursor Port Q Γ :=
      ⟨c.work, fun p => newOrigin p + (c.next p - oldOrigin p)⟩
    Segment M target mask owner (rebase start) (rebase finish)
      (reads.map (fun e => (e.1, newOrigin e.1 + (e.2 - oldOrigin e.1)))) := by
  let rebase (c : Cursor Port Q Γ) : Cursor Port Q Γ :=
    ⟨c.work, fun p => newOrigin p + (c.next p - oldOrigin p)⟩
  let eventMap (e : Port × ℕ) := (e.1, newOrigin e.1 + (e.2 - oldOrigin e.1))
  change Segment M target mask owner (rebase start) (rebase finish) (reads.map eventMap)
  induction run with
  | refl c => exact .refl (rebase c)
  | @next a b c scanned more here tickAB tail ih =>
    have here' : mask (rebase a).work.head = owner := here
    cases cmd : M a.work.state (a.work.tape a.work.head) with
    | halt => simp [tick, cmd] at tickAB
    | localStep q v d =>
      simp only [tick, cmd, Option.some.injEq, Prod.mk.injEq] at tickAB
      obtain ⟨rfl, rfl⟩ := tickAB
      let after : Cursor Port Q Γ :=
        ⟨⟨q, d.shift a.work.head, WorkBoundarySplice.write a.work.tape a.work.head v⟩, a.next⟩
      have tick' : tick M target (rebase a) = some (rebase after, none) := by
        simp [tick, rebase, cmd, after]
      exact .next here' tick' (ih above (by simpa using agree))
    | read p next =>
      simp only [tick, cmd, Option.some.injEq, Prod.mk.injEq] at tickAB
      obtain ⟨rfl, rfl⟩ := tickAB
      have valueEq : source p (a.next p) =
          target p (newOrigin p + (a.next p - oldOrigin p)) :=
        agree (p, a.next p) (by simp)
      have lower (j : Port) : oldOrigin j ≤
          Function.update a.next p (a.next p + 1) j := by
        by_cases same : j = p
        · subst j
          simpa using (above p).trans (Nat.le_succ _)
        · simpa [Function.update_of_ne same] using above j
      have counters :
          (fun j => newOrigin j + (Function.update a.next p (a.next p + 1) j - oldOrigin j)) =
            Function.update (fun j => newOrigin j + (a.next j - oldOrigin j)) p
              (newOrigin p + (a.next p - oldOrigin p) + 1) := by
        funext j
        by_cases same : j = p
        · subst j
          simp only [Function.update_self]
          have h := above p
          omega
        · simp only [Function.update_of_ne same]
      let after : Cursor Port Q Γ :=
        ⟨{a.work with state := next (source p (a.next p))}, Function.update a.next p (a.next p + 1)⟩
      have tick' : tick M target (rebase a) =
          some (rebase after, some (eventMap (p, a.next p))) := by
        simp [tick, rebase, cmd, valueEq, counters, eventMap, after]
      have htail := ih lower (fun e he => agree e (by simp [he]))
      simpa using (Segment.next here' tick' htail)

#print axioms solution
