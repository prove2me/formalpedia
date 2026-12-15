-- Prove2me | Definitions.hex_29.hex_28.Def_AdaptiveRefresh_Main_Reduction_SchedulerCosts
-- name    : AdaptiveRefresh_Main_Reduction_SchedulerCosts
-- status  : Definition
-- author  : @diandian
-- created : 2026-12-15T21:18:30.262433+00:00
-- url     : https://prove2.me/theorems/292802d4-acbd-5762-b09f-4c663e3595b8
-- title:
--   Work accounts for expander lifetimes and scheduler update prefixes
-- statement:
--   The accounts track work spent on child creation and deletions and the scheduler's work on each update prefix.
-- source:
--   Bernstein et al., §5.4, arXiv:2004.08432v3, https://arxiv.org/pdf/2004.08432v3#page=30

import Definitions.hex_94.hex_20.Def_AdaptiveRefresh_Main_Reduction_PieceBatches

set_option autoImplicit false

namespace AdaptiveRefresh.Main.Reduction

structure ChildWorkAccount where
  creationRecords : ℕ
  deletions : ℕ
  startupWork : ℕ
  deletionWork : ℕ

def ChildWorkAccount.records (a : ChildWorkAccount) : ℕ :=
  a.creationRecords + a.deletions

def ChildWorkAccount.work (a : ChildWorkAccount) : ℕ :=
  a.startupWork + a.deletionWork

theorem scheduler_callback_gap_le_work {old new virtual : ℕ}
    (growth : new ≤ old+virtual) (shrinkage : old ≤ new+2*virtual) :
    max old new-min old new ≤ 2*virtual := by
  rcases le_total old new with up|down
  · rw [max_eq_right up,min_eq_left up]; omega
  · rw [max_eq_left down,min_eq_right down]; omega

structure ChildDeletionCharge (callbackRate : ℕ) where
  deletions : ℕ
  virtual : ℕ
  physical : ℕ
  idle : deletions = 0 → physical = 0
  paid : physical ≤ callbackRate*(3*virtual+deletions)

def ChildDeletionCharge.empty (callbackRate : ℕ) : ChildDeletionCharge callbackRate :=
  ⟨0,0,0,fun _ => rfl,by simp⟩

def ChildDeletionCharge.advance {callbackRate : ℕ} (current : ChildDeletionCharge callbackRate)
    (virtualTicks physicalTicks oldHeight newHeight : ℕ)
    (growth : newHeight ≤ oldHeight+virtualTicks)
    (shrink : oldHeight ≤ newHeight+2*virtualTicks)
    (work : physicalTicks ≤ callbackRate*
      (virtualTicks+(max oldHeight newHeight-min oldHeight newHeight)+1)) :
    ChildDeletionCharge callbackRate where
  deletions := current.deletions+1
  virtual := current.virtual+virtualTicks
  physical := current.physical+physicalTicks
  idle := by omega
  paid := by
    have gap := scheduler_callback_gap_le_work growth shrink
    have step : physicalTicks ≤ callbackRate*(3*virtualTicks+1) :=
      work.trans (Nat.mul_le_mul_left _ (by omega))
    calc
      _ ≤ callbackRate*(3*current.virtual+current.deletions)+callbackRate*(3*virtualTicks+1) :=
        Nat.add_le_add current.paid step
      _ = _ := by ring

def ChildDeletionCharge.toWorkAccount {callbackRate : ℕ}
    (account : ChildDeletionCharge callbackRate) (creationRecords startupWork : ℕ) : ChildWorkAccount :=
  ⟨creationRecords,account.deletions,startupWork,account.physical⟩

theorem scheduler_replace_work_account (before after : List ChildWorkAccount) (old next : ChildWorkAccount)
    {records ticks : ℕ} (counted : next.records = old.records+records)
    (charged : next.work = old.work+ticks) :
    (((before++next::after).map ChildWorkAccount.records).sum =
      ((before++old::after).map ChildWorkAccount.records).sum+records) ∧
    (((before++next::after).map ChildWorkAccount.work).sum =
      ((before++old::after).map ChildWorkAccount.work).sum+ticks) := by
  simp only [List.map_append,List.map_cons,List.sum_append,List.sum_cons,counted,charged]
  constructor <;> omega

structure SchedulerPrefixCharge (rootRate administrativeRate loadRate eraseRate : ℕ)
    (rows sourceWork frames total : ℕ) where
  root : ℕ
  administrative : ℕ
  accounts : List ChildWorkAccount
  records : (accounts.map ChildWorkAccount.records).sum ≤ rows
  samplers : ∀ a ∈ accounts, a.startupWork ≤ loadRate*a.creationRecords ∧
    (a.deletions = 0 → a.deletionWork = 0) ∧ a.deletionWork ≤ eraseRate*(a.deletions+1)
  rootBound : root ≤ rootRate*(sourceWork+frames)
  administrativeBound : administrative ≤ administrativeRate*(rows+frames)
  charged : total ≤ root+administrative+(accounts.map ChildWorkAccount.work).sum

def SchedulerPrefixCharge.after_first_frame (rootRate administrativeRate loadRate eraseRate slots : ℕ) :
    SchedulerPrefixCharge rootRate administrativeRate loadRate eraseRate 0 0 0 0 where
  root := 0
  administrative := 0
  accounts := List.replicate slots ⟨0,0,0,0⟩
  records := by simp [ChildWorkAccount.records]
  samplers := by
    intro account member
    have empty : account = (⟨0,0,0,0⟩ : ChildWorkAccount) := (List.mem_replicate.mp member).2
    subst account
    simp
  rootBound := Nat.zero_le _
  administrativeBound := Nat.zero_le _
  charged := Nat.zero_le _

def SchedulerPrefixCharge.birth
    {rootRate administrativeRate loadRate eraseRate rows sourceWork frames total records work : ℕ}
    (prior : SchedulerPrefixCharge rootRate administrativeRate loadRate eraseRate rows sourceWork frames total)
    (budget : work ≤ loadRate*records) :
    SchedulerPrefixCharge rootRate administrativeRate loadRate eraseRate (rows+records) sourceWork frames (total+work) where
  root := prior.root
  administrative := prior.administrative
  accounts := ⟨records,0,work,0⟩::prior.accounts
  records := by simp only [List.map_cons,List.sum_cons,ChildWorkAccount.records,Nat.add_zero]; have := prior.records; omega
  samplers := by
    intro a member
    rcases List.mem_cons.mp member with rfl | kept
    · exact ⟨budget,fun _ => rfl,Nat.zero_le _⟩
    · exact prior.samplers a kept
  rootBound := prior.rootBound
  administrativeBound := prior.administrativeBound.trans (Nat.mul_le_mul_left _ (by omega))
  charged := by
    simp only [List.map_cons,List.sum_cons,ChildWorkAccount.work,Nat.add_zero]
    have := prior.charged
    omega

def SchedulerPrefixCharge.erase
    {rootRate administrativeRate loadRate eraseRate rows sourceWork frames total work : ℕ}
    (prior : SchedulerPrefixCharge rootRate administrativeRate loadRate eraseRate rows sourceWork frames total)
    (before after : List ChildWorkAccount) (account : ChildWorkAccount)
    (found : prior.accounts = before++account::after)
    (budget : account.deletionWork+work ≤ eraseRate*(account.deletions+2)) :
    SchedulerPrefixCharge rootRate administrativeRate loadRate eraseRate (rows+1) sourceWork frames (total+work) := by
  let updated : ChildWorkAccount :=
    {account with deletions := account.deletions+1, deletionWork := account.deletionWork+work}
  have totals := scheduler_replace_work_account before after account updated
    (records := 1) (ticks := work)
    (by simp [updated,ChildWorkAccount.records,Nat.add_assoc]) (by simp [updated,ChildWorkAccount.work,Nat.add_assoc])
  refine ⟨prior.root,prior.administrative,before++updated::after,?_,?_ ,
    prior.rootBound,
    prior.administrativeBound.trans (Nat.mul_le_mul_left _ (by omega)),?_⟩
  · rw [totals.1,← found]
    have := prior.records
    omega
  · intro a member
    rcases List.mem_append.mp member with earlier | following
    · exact prior.samplers a (by rw [found]; exact List.mem_append_left _ earlier)
    · rcases List.mem_cons.mp following with rfl | later
      · have old := prior.samplers account (by rw [found]; simp)
        exact ⟨old.1,by simp [updated],by simpa [updated,Nat.add_assoc] using budget⟩
      · exact prior.samplers a (by rw [found]; simp [later])
  · rw [totals.2,← found]
    have := prior.charged
    omega

def SchedulerPrefixCharge.advance_frame
    {rootRate administrativeRate loadRate eraseRate rows sourceWork frames total : ℕ}
    (previous : SchedulerPrefixCharge rootRate administrativeRate loadRate eraseRate rows sourceWork frames total)
    (report sourceTicks rootTicks adminTicks childTicks spent : ℕ) (accounts : List ChildWorkAccount)
    (root : rootTicks ≤ rootRate*(sourceTicks+1))
    (administrative : adminTicks ≤ administrativeRate*(report+1))
    (records : (accounts.map ChildWorkAccount.records).sum ≤ (previous.accounts.map ChildWorkAccount.records).sum+report)
    (samplers : ∀ a ∈ accounts, a.startupWork ≤ loadRate*a.creationRecords ∧
      (a.deletions = 0 → a.deletionWork = 0) ∧ a.deletionWork ≤ eraseRate*(a.deletions+1))
    (child : (previous.accounts.map ChildWorkAccount.work).sum+childTicks ≤ (accounts.map ChildWorkAccount.work).sum)
    (spentBy : spent ≤ rootTicks+adminTicks+childTicks) :
    SchedulerPrefixCharge rootRate administrativeRate loadRate eraseRate (rows+report) (sourceWork+sourceTicks)
      (frames+1) (total+spent) where
  root := previous.root+rootTicks
  administrative := previous.administrative+adminTicks
  accounts := accounts
  records := records.trans (Nat.add_le_add_right previous.records _)
  samplers := samplers
  rootBound := by
    rw [show sourceWork+sourceTicks+(frames+1) = (sourceWork+frames)+(sourceTicks+1) by omega,Nat.mul_add]
    exact Nat.add_le_add previous.rootBound root
  administrativeBound := by
    rw [show rows+report+(frames+1) = (rows+frames)+(report+1) by omega,Nat.mul_add]
    exact Nat.add_le_add previous.administrativeBound administrative
  charged := by
    have before := previous.charged
    omega

def SchedulerPrefixCharge.frame_from_sampler_charge
    {rootRate adminRate birthRate eraseRate rows sourceWork frames total : ℕ}
    (previous : SchedulerPrefixCharge rootRate adminRate birthRate eraseRate rows sourceWork frames total)
    {report sourceTicks rootTicks adminTicks childTicks spent : ℕ}
    (samplers : SchedulerPrefixCharge 0 0 birthRate eraseRate
      ((previous.accounts.map ChildWorkAccount.records).sum+report) 0 0
      ((previous.accounts.map ChildWorkAccount.work).sum+childTicks))
    (root : rootTicks ≤ rootRate*(sourceTicks+1)) (administrative : adminTicks ≤ adminRate*(report+1))
    (spentBy : spent ≤ rootTicks+adminTicks+childTicks) :
    SchedulerPrefixCharge rootRate adminRate birthRate eraseRate (rows+report) (sourceWork+sourceTicks)
      (frames+1) (total+spent) := by
  have rootZero : samplers.root = 0 := by simpa using samplers.rootBound
  have adminZero : samplers.administrative = 0 := by simpa using samplers.administrativeBound
  have children := samplers.charged
  rw [rootZero,adminZero,zero_add,zero_add] at children
  exact previous.advance_frame report sourceTicks rootTicks adminTicks childTicks spent samplers.accounts
    root administrative samplers.records samplers.samplers children spentBy

def SchedulerPrefixCharge.reindex
    {rootRate adminRate birthRate eraseRate rows sourceWork frames total rows' sourceWork' frames' total' : ℕ}
    (charge : SchedulerPrefixCharge rootRate adminRate birthRate eraseRate rows sourceWork frames total)
    (records : rows = rows') (source : sourceWork = sourceWork') (count : frames = frames') (elapsed : total = total') :
    SchedulerPrefixCharge rootRate adminRate birthRate eraseRate rows' sourceWork' frames' total' where
  root := charge.root
  administrative := charge.administrative
  accounts := charge.accounts
  records := records ▸ charge.records
  samplers := charge.samplers
  rootBound := by rw [← source,← count]; exact charge.rootBound
  administrativeBound := by rw [← records,← count]; exact charge.administrativeBound
  charged := elapsed ▸ charge.charged

def SchedulerPrefixCharge.sampler_frame_start
    {rootRate adminRate birthRate eraseRate rows sourceWork frames total : ℕ}
    (previous : SchedulerPrefixCharge rootRate adminRate birthRate eraseRate rows sourceWork frames total) :
    SchedulerPrefixCharge 0 0 birthRate eraseRate (previous.accounts.map ChildWorkAccount.records).sum 0 0
      (previous.accounts.map ChildWorkAccount.work).sum :=
  ⟨0,0,previous.accounts,le_rfl,previous.samplers,Nat.zero_le _,Nat.zero_le _,by simp⟩

structure SchedulerFrameAccounts (birthRate eraseRate baseRecords baseWork records work nextSlot : ℕ) where
  charge : SchedulerPrefixCharge 0 0 birthRate eraseRate (baseRecords+records) 0 0 (baseWork+work)
  slots : charge.accounts.length+2 = nextSlot

def SchedulerFrameAccounts.skip
    {birthRate eraseRate baseRecords baseWork records paid work nextSlot nextSlot' : ℕ}
    (previous : SchedulerFrameAccounts birthRate eraseRate baseRecords baseWork records work nextSlot)
    (unusedRecords : records ≤ paid) (sameAllocation : nextSlot' = nextSlot) :
    SchedulerFrameAccounts birthRate eraseRate baseRecords baseWork paid work nextSlot' := by
  let c := previous.charge
  refine ⟨⟨c.root,c.administrative,c.accounts,c.records.trans (Nat.add_le_add_left unusedRecords _),
    c.samplers,c.rootBound,?_,c.charged⟩,previous.slots.trans sameAllocation.symm⟩
  simpa using c.administrativeBound

def SchedulerFrameAccounts.birth
    {birthRate eraseRate baseRecords baseWork records work nextSlot newRecords ticks : ℕ}
    (previous : SchedulerFrameAccounts birthRate eraseRate baseRecords baseWork records work nextSlot)
    (budget : ticks ≤ birthRate*newRecords) :
    SchedulerFrameAccounts birthRate eraseRate baseRecords baseWork (records+newRecords) (work+ticks) (nextSlot+1) := by
  let c := previous.charge.birth budget
  have count : c.accounts.length+2 = nextSlot+1 := by
    dsimp [c,SchedulerPrefixCharge.birth]
    have := previous.slots
    omega
  have paid : (c.accounts.map ChildWorkAccount.records).sum ≤ baseRecords+(records+newRecords) := by
    simpa only [Nat.add_assoc] using c.records
  have charged : baseWork+(work+ticks) ≤ c.root+c.administrative+(c.accounts.map ChildWorkAccount.work).sum := by
    simpa only [Nat.add_assoc] using c.charged
  exact ⟨⟨c.root,c.administrative,c.accounts,paid,c.samplers,c.rootBound,by simpa using c.administrativeBound,charged⟩,count⟩

def SchedulerFrameAccounts.erase
    {birthRate eraseRate baseRecords baseWork records work nextSlot ticks : ℕ}
    (previous : SchedulerFrameAccounts birthRate eraseRate baseRecords baseWork records work nextSlot)
    (before after : List ChildWorkAccount) (account : ChildWorkAccount)
    (found : previous.charge.accounts = before++account::after)
    (budget : account.deletionWork+ticks ≤ eraseRate*(account.deletions+2)) :
    SchedulerFrameAccounts birthRate eraseRate baseRecords baseWork (records+1) (work+ticks) nextSlot := by
  let c := previous.charge.erase before after account found budget
  have count : c.accounts.length+2 = nextSlot := by
    have length : previous.charge.accounts.length = (before++account::after).length := congrArg List.length found
    dsimp [c,SchedulerPrefixCharge.erase]
    simp only [List.length_append,List.length_cons] at length ⊢
    have := previous.slots
    omega
  have paid : (c.accounts.map ChildWorkAccount.records).sum ≤ baseRecords+(records+1) := by
    simpa only [Nat.add_assoc] using c.records
  have charged : baseWork+(work+ticks) ≤ c.root+c.administrative+(c.accounts.map ChildWorkAccount.work).sum := by
    simpa only [Nat.add_assoc] using c.charged
  exact ⟨⟨c.root,c.administrative,c.accounts,paid,c.samplers,c.rootBound,by simpa using c.administrativeBound,charged⟩,count⟩

theorem SchedulerFrameAccounts.allocated_index
    {birthRate eraseRate baseRecords baseWork records work nextSlot slot : ℕ}
    (accounts : SchedulerFrameAccounts birthRate eraseRate baseRecords baseWork records work nextSlot)
    (child : 2 ≤ slot) (allocated : slot < nextSlot) :
    nextSlot-1-slot < accounts.charge.accounts.length := by
  have lengths := accounts.slots
  omega

def SchedulerFrameAccounts.erase_at
    {birthRate eraseRate baseRecords baseWork records work nextSlot ticks slot : ℕ}
    (previous : SchedulerFrameAccounts birthRate eraseRate baseRecords baseWork records work nextSlot)
    (child : 2 ≤ slot) (allocated : slot < nextSlot)
    (budget : let index := nextSlot-1-slot
      let account := previous.charge.accounts[index]'(previous.allocated_index child allocated)
      account.deletionWork+ticks ≤ eraseRate*(account.deletions+2)) :
    SchedulerFrameAccounts birthRate eraseRate baseRecords baseWork (records+1) (work+ticks) nextSlot := by
  let index := nextSlot-1-slot
  let all := previous.charge.accounts
  have room : index < all.length := previous.allocated_index child allocated
  have place : all = all.take index ++ all[index] :: all.drop (index+1) := by
    rw [← List.drop_eq_getElem_cons room,List.take_append_drop]
  exact previous.erase (all.take index) (all.drop (index+1)) all[index] place budget

def PieceEdit.creates : PieceEdit → Bool
  | .create _ _ _ => true
  | _ => false

private def graphIDs (G : Graph) : Finset ℕ := (G.map Edge.id).toFinset

end AdaptiveRefresh.Main.Reduction


