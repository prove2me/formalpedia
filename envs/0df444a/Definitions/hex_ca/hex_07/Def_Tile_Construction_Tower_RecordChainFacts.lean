-- Prove2me | Definitions.hex_ca.hex_07.Def_Tile_Construction_Tower_RecordChainFacts
-- name    : Tile_Construction_Tower_RecordChainFacts
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-11-25T22:27:45.081215+00:00
-- url     : https://prove2.me/theorems/ca07decf-f6af-4d6d-a925-e3b16c0caecd
-- title:
--   Tile.Construction.Tower.RecordChainFacts
-- statement:
--   # Chain invariants -/.
--
--   Definition layer of module `Tile.Construction.Tower.RecordChainFacts` from the Lean formalization of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679), repository commit `d6ffe97ae`: the module's definitions, structures and instances needed by the Theorem 1.3 nodes, with the small lemmas those definitions depend on, copied verbatim.
-- source:
--   https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Tower/RecordChainFacts.lean

import Definitions.hex_e2.hex_d5.Def_Tile_Construction_Tower_RecordChain

set_option autoImplicit false

namespace Tile.Construction.Tower.RecordChainFacts

open Tile.ATAM Tile.Geometry Tile.Blocks Tile.Simulation

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source

open Tile.Construction.Passes.Cbp.Adm0 Tile.Construction.Passes.Out.OutgoingSource

open Tile.Construction.Tower.RecordReindex

open Tile.Construction.Tower.PullbackAncestry Tile.Construction.Tower.PullbackMaterials

open Tile.Construction.Tower.FrozenBirthContract Tile.Construction.Tower.RecordChain

open Classical

noncomputable section

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Labels.Inventory.r5Inventory
  Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam
      Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
  Tile.Construction.Passes.Delay.DepositRepairStock.E
      Tile.Construction.Passes.Delay.DepositRepairStock.N

attribute [local irreducible] Tile.Construction.Passes.Delay.DepositRepairLabels.oldStock
  Tile.Construction.Passes.Delay.DepositRepairLabels.oldStrings
      Tile.Construction.Passes.Delay.DepositRepairLabels.oldLengths
      Tile.Construction.Passes.Delay.DepositRepairLabels.M

attribute [local irreducible] Tile.Construction.Platform.Construction.simulator
    Tile.Construction.Platform.Construction.codeData

variable {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length = 1}

section Facts

variable (clean : CleanAndRootOwnership code hcode hseed)
  (birth : FrozenFiniteBirth code hcode hseed clean)
  {G X : (simulator code hcode hseed).State} {c : SourceCertificate code hcode hseed G}
  (T : OrderedTarget code hcode hseed c X)

/-- The facts relating a copied record at `i` to the old record of `o`. -/
def OldFacts (S : Stage code hcode hseed) (i : Fin S.L.length) (o : c.history.NonseedOccurrence) :
    Prop :=
  (S.raw.sourceAlias i).val = (c.raw.sourceAlias o).val ∧
  (S.anc.registration i).source = AuthSource.reindex T.h.rankMap
      (c.ancestry.registration o).source ∧
  CertificateTransport.Atom T.h.rankMap (c.raw.parent o).atom (S.raw.parent i).atom ∧
  (S.raw.parent i).direction = (c.raw.parent o).direction ∧
  (∀ (q : c.history.NonseedOccurrence)
    (hq : (c.raw.parent o).atom.ref = .birth (c.history.rank q)),
    ∃ q' : Fin S.L.length, q'.val = T.h.rankMap (c.history.rank q) ∧
      ∃ hq' : (S.raw.parent i).atom.ref = .birth (S.hist.rank q'),
        CertificateTransport.Decoration T.h.rankMap (c.ancestry.represented_parent o q hq)
          (S.anc.represented_parent i q' hq')) ∧
  (∀ (TT : SourceMaterial.Stage code)
    (hT : SourceMaterial.stage (c.ancestry.registration o).source = some TT),
    ∃ occ : c.history.NonseedOccurrence → Fin S.L.length,
      (∀ w, c.history.rank w ≤ c.history.rank o → (occ w).val = T.h.rankMap (c.history.rank w)) ∧
      ∃ (TT' : SourceMaterial.Stage code)
        (hT' : SourceMaterial.stage (S.anc.registration i).source = some TT'),
        CertificateTransport.Material T.h.rankMap occ (c.materials.material o TT hT)
          (S.mat.material i TT' hT'))

/-- The copied record at the new event satisfies the old facts. -/
theorem copyStage_oldFacts (s : Stage code hcode hseed)
    (pl : (simulator code hcode hseed).Placement)
    (en : (simulator code hcode hseed).CanAttach s.X pl.position pl.tile)
    (o : c.history.NonseedOccurrence) (hc : CopyOK T s o) (hp : pl = c.history.placement o)
    (i : Fin (copyStage clean T s pl en o hc hp).L.length) (hi : i.val = s.L.length) :
    OldFacts T (copyStage clean T s pl en o hc hp) i o := by
  have hz : ¬ (i : Fin (s.L ++ [pl]).length).val < s.L.length := by
    change ¬ i.val < s.L.length
    rw [hi]
    exact lt_irrefl _
  have e := copyFamily_old clean T s pl en o hc hp i hz
  generalize hsrc : copyFamily clean T s pl en o hc hp = src at e
  have coh : Coherent src := hsrc ▸ copyCoherent clean T s pl en o hc hp
  -- every fact about `src i` is transported to the concrete old source
  have key : ∀ (S' : Src (appendHist s pl en) i), src i = S' →
      ((rawG src).sourceAlias i).val = (S'.Q.raw.sourceAlias S'.x).val ∧
      CertificateTransport.Atom S'.rk (S'.Q.raw.parent S'.x).atom ((rawG src).parent i).atom ∧
      ((rawG src).parent i).direction = (S'.Q.raw.parent S'.x).direction ∧
      (∀ (q : S'.Q.history.NonseedOccurrence)
        (hq : (S'.Q.raw.parent S'.x).atom.ref = .birth (S'.Q.history.rank q)),
        ∃ hq' : ((rawG src).parent i).atom.ref = .birth ((appendHist s pl en).rank (S'.toB q)),
          CertificateTransport.Decoration S'.rk (S'.Q.ancestry.represented_parent S'.x q hq)
            ((ancG src coh).represented_parent i (S'.toB q) hq')) ∧
      (∀ (TT : SourceMaterial.Stage code)
        (hT : SourceMaterial.stage (S'.Q.ancestry.registration S'.x).source = some TT)
        (TT' : SourceMaterial.Stage code)
        (hT' : SourceMaterial.stage ((ancG src coh).registration i).source = some TT'),
        CertificateTransport.Material S'.rk S'.toB (S'.Q.materials.material S'.x TT hT)
          ((materialsG src coh).material i TT' hT')) := by
    intro S' eS
    subst eS
    refine ⟨alias_rel src i,parent_rel src i,direction_rel src i,?_,?_⟩
    · intro q hq
      exact ⟨parent_occurrence_rel src i q hq,parentDecoration_rel src coh i _ q hq _⟩
    · intro TT hT TT' hT'
      exact material_rel src coh i TT hT TT' hT'
  obtain ⟨k1,k2,k3,k4,k5⟩ := key _ e
  have hsrcB : srcB src i = AuthSource.reindex T.h.rankMap (c.ancestry.registration o).source := by
    unfold srcB
    rw [e]
    rfl
  subst hsrc
  refine ⟨k1,hsrcB,k2,k3,?_,?_⟩
  · intro q hq
    have hqo : c.history.rank q < c.history.rank o := by
      have := (c.raw.parent o).atom.earlier
      rw [hq] at this
      exact this
    obtain ⟨hq',hd⟩ := k4 q hq
    refine ⟨(oldSrc T s pl en o hc hp i (not_lt_eq s pl i hz)).toB q,?_,hq',hd⟩
    exact (oldSrc T s pl en o hc hp i (not_lt_eq s pl i hz)).toB_rank (Nat.le_of_lt hqo)
  · intro TT hT
    refine ⟨(oldSrc T s pl en o hc hp i (not_lt_eq s pl i hz)).toB,?_,
      Tile.Construction.Tower.RecipeReindex.Stage.reindex T.h.rankMap TT,?_,k5 TT hT _ _⟩
    · intro w hw
      exact (oldSrc T s pl en o hc hp i (not_lt_eq s pl i hz)).toB_rank hw
    · change SourceMaterial.stage (srcB (copyFamily clean T s pl en o hc hp)
        (i : (appendHist s pl en).NonseedOccurrence)) = _
      rw [hsrcB,Tile.Construction.Tower.RecipeReindex.stage_reindex,hT]
      rfl

theorem length_le (k : ℕ) : (chain clean birth T k).L.length ≤ k := by
  induction k with
  | zero => exact le_refl _
  | succ k ih =>
    rcases step_cases clean birth T (chain clean birth T k) with hs | ⟨y,_,hL,_⟩
    · change (step clean birth T (chain clean birth T k)).L.length ≤ k+1
      rw [hs]
      exact Nat.le_succ_of_le ih
    · change (step clean birth T (chain clean birth T k)).L.length ≤ k+1
      rw [hL,List.length_append,List.length_singleton]
      exact Nat.succ_le_succ ih

theorem matches_chain (k : ℕ) : Matches T.J (chain clean birth T k).L := by
  induction k with
  | zero => intro n hn; exact absurd hn (Nat.not_lt_zero _)
  | succ k ih =>
    rcases step_cases clean birth T (chain clean birth T k) with hs | ⟨y,hy,hL,_⟩
    · change Matches T.J (step clean birth T (chain clean birth T k)).L
      rw [hs]
      exact ih
    · change Matches T.J (step clean birth T (chain clean birth T k)).L
      rw [hL]
      exact matches_snoc T.J ih y hy

/-- While `J` has events of all ranks below `k`, the chain is on track. -/
theorem on_track (k : ℕ) (hk : ∀ i, i < k → ∃ z : T.J.NonseedOccurrence, T.J.rank z = i) :
    (chain clean birth T k).L.length = k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have ih' := ih (fun i hi => hk i (Nat.lt_succ_of_lt hi))
    obtain ⟨y,hy⟩ := hk k (Nat.lt_succ_self k)
    have hy' : T.J.rank y = (chain clean birth T k).L.length := hy.trans ih'.symm
    have en := canAttach_of_matches T.J (chain clean birth T k).run
      (matches_chain clean birth T k) y hy'
    change (step clean birth T (chain clean birth T k)).L.length = k+1
    rw [step_eq clean birth T _ y hy' en,(stepAt_facts clean birth T _ y en).1,
      List.length_append,ih']
    rfl

/-- A grown step is a real step at the event of rank `m`. -/
theorem event_at (m : ℕ) (hlen : m < (chain clean birth T (m+1)).L.length) :
    (chain clean birth T m).L.length = m ∧
      ∃ (y : T.J.NonseedOccurrence) (hy : T.J.rank y = (chain clean birth T m).L.length)
        (en : (simulator code hcode hseed).CanAttach (chain clean birth T m).X
          (T.J.placement y).position (T.J.placement y).tile),
        chain clean birth T (m+1) = stepAt clean birth T (chain clean birth T m) y en := by
  have hm : (chain clean birth T m).L.length = m := by
    rcases chain_length_or_stop clean birth T m with h | h
    · exact h
    · rw [h] at hlen
      exact absurd (length_le clean birth T m) (Nat.not_le_of_lt hlen)
  refine ⟨hm,?_⟩
  rcases step_cases clean birth T (chain clean birth T m) with hs | ⟨y,hy,_,_⟩
  · exfalso
    have : chain clean birth T (m+1) = chain clean birth T m := hs
    rw [this,hm] at hlen
    exact lt_irrefl _ hlen
  · have en := canAttach_of_matches T.J (chain clean birth T m).run
      (matches_chain clean birth T m) y hy
    exact ⟨y,hy,en,step_eq clean birth T _ y hy en⟩

theorem lookup_chain (m : ℕ) (n : ℕ) (hn : n < (chain clean birth T m).L.length) :
    (chain clean birth T m).hist.lookup n = T.J.lookup n :=
  matches_chain clean birth T m n hn

/-- At the step of an old image the record of `o` is copied, with its source reindexed. -/
theorem old_at_step (m : ℕ) : ∀ (o : c.history.NonseedOccurrence),
    T.h.rankMap (c.history.rank o) = m → ∀ (hk : m < (chain clean birth T (m+1)).L.length),
    ((chain clean birth T (m+1)).anc.registration ⟨m,hk⟩).source =
        AuthSource.reindex T.h.rankMap (c.ancestry.registration o).source ∧
      OldFacts T (chain clean birth T (m+1)) ⟨m,hk⟩ o := by
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro o hom hk
    obtain ⟨hm,y,hy,en,heq⟩ := event_at clean birth T m hk
    have hyo : T.io o = y := by
      apply Tile.Construction.Tower.KeptHistory.rank_injective'
      rw [T.hrank,hom,hy,hm]
    subst hyo
    have hc : CopyOK T (chain clean birth T m) o := by
      refine ⟨hm.trans hom.symm,?_,?_⟩
      · intro n hn
        have hfn : T.h.rankMap n < (chain clean birth T m).L.length := by
          rw [hm,← hom]
          exact rk_strict T o _ _ (Nat.le_of_lt hn) (le_refl _) hn
        rw [lookup_chain clean birth T m _ hfn]
        obtain ⟨w,hw⟩ := exists_rank_of_le c.history (Nat.le_of_lt hn)
        have hl := SourceHistory.lookup_rank c.history w
        rw [hw] at hl
        rw [hl]
        exact T.h.lookup_preserved n _ _ hl
      · intro q hq hfq
        obtain ⟨hfq',hs⟩ := source_stable clean birth T m _ hfq
        rw [hs]
        exact (ih _ (by rw [← hm]; exact hfq) q rfl hfq').1
    rw [stepAt_old clean birth T _ (T.io o) en o rfl hc] at heq
    have gen : ∀ S, S = copyStage clean T (chain clean birth T m) (T.J.placement (T.io o)) en o hc
        ((congrArg T.J.placement (rfl : T.io o = T.io o)).symm.trans (T.hnode o)) →
        ∀ hk' : m < S.L.length,
          (S.anc.registration ⟨m,hk'⟩).source =
            AuthSource.reindex T.h.rankMap (c.ancestry.registration o).source ∧
          OldFacts T S ⟨m,hk'⟩ o := by
      intro S hS
      subst hS
      intro hk'
      have hf := copyStage_oldFacts clean T (chain clean birth T m) _ en o hc _ ⟨m,hk'⟩ hm.symm
      exact ⟨hf.2.1,hf⟩
    exact gen _ heq hk

/-- The record at the image of every old occurrence is its copy. -/
theorem chain_oldFacts (o : c.history.NonseedOccurrence)
    (hk : T.h.rankMap (c.history.rank o) < (chain clean birth T
        (T.h.rankMap (c.history.rank o)+1)).L.length) :
    OldFacts T (chain clean birth T (T.h.rankMap (c.history.rank o)+1)) ⟨_,hk⟩ o :=
  (old_at_step clean birth T _ o rfl hk).2

end Facts

end

end Tile.Construction.Tower.RecordChainFacts


