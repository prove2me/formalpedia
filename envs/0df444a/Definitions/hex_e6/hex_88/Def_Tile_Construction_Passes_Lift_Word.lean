-- Prove2me | Definitions.hex_e6.hex_88.Def_Tile_Construction_Passes_Lift_Word
-- name    : Tile_Construction_Passes_Lift_Word
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-11-25T09:33:30.521799+00:00
-- url     : https://prove2.me/theorems/e688ec6d-60df-404b-a79e-7ea1268e50ac
-- title:
--   Tile.Construction.Passes.Lift.Word
-- statement:
--   The LIFT₁ word of an outgoing chain (W3 of `docs/r5-transport-proof.md` §1.3).
--
--   Definition layer of module `Tile.Construction.Passes.Lift.Word` from the Lean formalization of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679), repository commit `d6ffe97ae`: the module's definitions, structures and instances needed by the Theorem 1.3 nodes, with the small lemmas those definitions depend on, copied verbatim.
-- source:
--   https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Passes/Lift/Word.lean

import Definitions.hex_6f.hex_e1.Def_Tile_Construction_Passes_Lift_LftCodebook
import Definitions.hex_26.hex_65.Def_Tile_Construction_Passes_Out_OutgoingSource

set_option autoImplicit false

namespace Tile.Construction.Passes.Lift.Word

open Tile.Construction.Encoding.SideEncoder (Mark)

open Tile.Construction.Passes.Out.CarriedWord (Content Marks render recsFrom postSyms sTarget digVal)

open Tile.Construction.Select.SiteIndex (bits)

open Tile.Construction.Select.Select (encF enc)

open Tile.Construction.Passes.Lift.LftCodebook (tableRun phi preRow)

open Tile.Construction.Passes.Out.OutgoingSource (Engine)

open _root_.Tile.Construction.Passes.Lift.Lft1Control (State written step initial finalKey)

open Tile.Construction.Seed.MacroSeedWord (seedCB)

theorem bitRun_lift1 : ∀ (s : State) (w : List Bool),
    Tile.Construction.Passes.Out.OutgoingSource.bitRun (Engine.delta .lift1) s w = tableRun s w
  | _, [] => rfl
  | s, b :: w => by
      have ih := bitRun_lift1 (step s b) w
      simp only [Tile.Construction.Passes.Out.OutgoingSource.bitRun, tableRun, Engine.delta]
      rw [ih]
      rfl

theorem engine_lift1_eq (w : List Bool) :
    Engine.output .lift1 w = (tableRun initial w).1 ∧
      Engine.finalState .lift1 w = (tableRun initial w).2 := by
  have h := bitRun_lift1 initial w
  exact ⟨congrArg Prod.fst h, congrArg Prod.snd h⟩

/-- The table, from `s`, reads `l`, writes `o` and ends at `s'`. -/
def Runs (s : State) (l o : List Bool) (s' : State) : Prop := tableRun s l = (o, s')

theorem tableRun_append (s : State) (l₁ l₂ : List Bool) :
    tableRun s (l₁ ++ l₂) =
      ((tableRun s l₁).1 ++ (tableRun (tableRun s l₁).2 l₂).1,
        (tableRun (tableRun s l₁).2 l₂).2) := by
  induction l₁ generalizing s with
  | nil => rfl
  | cons b l ih => simp [tableRun, ih]

theorem Runs.append {s s₁ s₂ : State} {l₁ l₂ o₁ o₂ : List Bool} (h₁ : Runs s l₁ o₁ s₁)
    (h₂ : Runs s₁ l₂ o₂ s₂) : Runs s (l₁ ++ l₂) (o₁ ++ o₂) s₂ := by
  unfold Runs at *
  rw [tableRun_append, h₁]
  simp only
  rw [h₂]

theorem Runs.nil (s : State) : Runs s [] [] s := rfl

theorem Runs.state {s s₁ s₂ : State} {l o : List Bool} (h : Runs s l o s₁) (e : s₁ = s₂) :
    Runs s l o s₂ := e ▸ h

theorem encF_S (b : Bool) : encF (.S b) = Tile.Construction.Passes.Lift.SourceBits.bits
    (Tile.Construction.Passes.Lift.SourceBits.separator b) := by
  cases b <;> rfl

theorem encF_D (b : Bool) : encF (.D b) = Tile.Construction.Passes.Lift.SourceBits.bits
    (Tile.Construction.Passes.Lift.SourceBits.digit b) := by
  cases b <;> rfl

theorem encF_P (b : Bool) : encF (.P b) = Tile.Construction.Passes.Lift.SourceBits.bits
    (Tile.Construction.Passes.Lift.SourceBits.bit b) := by
  cases b <;> rfl

theorem encF_cnt (b a : Bool) :
    encF (.cnt b a) = Tile.Construction.Passes.Lift.SourceBits.bits
        (Tile.Construction.Passes.Lift.SourceBits.bit b) ++
      Tile.Construction.Passes.Lift.SourceBits.bits (Tile.Construction.Passes.Lift.SourceBits.bit
          a) := by
  cases b <;> cases a <;> rfl

theorem encF_B (s d : Bool) : encF (.B s d) = Tile.Construction.Passes.Lift.SourceBits.bits
    (Tile.Construction.Passes.Lift.SourceBits.record s d) := by
  cases s <;> cases d <;> rfl

theorem encF_SEG (l : Bool) : encF (.SEG l) = Tile.Construction.Passes.Lift.SourceBits.bits
    (Tile.Construction.Passes.Lift.SourceBits.segment l) := by
  cases l <;> rfl

theorem encF_E : encF .E = Tile.Construction.Passes.Lift.SourceBits.bits
    Tile.Construction.Passes.Lift.SourceBits.endSymbol := rfl

theorem encF_flag (m : Mark) (em t : Bool) :
    encF (.flag m em t) = Tile.Construction.Passes.Lift.SourceBits.bits
      (Tile.Construction.Passes.Lift.SourceBits.make true (decide (m ≠ Mark.n))
          (decide (m = Mark.f)) em t false) := by
  cases m <;> cases em <;> cases t <;> rfl

/-- The two turn digits lead to the `pre` row of distance `sTarget k`. -/
theorem digits_run (d₁ d₂ : Bool) (hk : (d₁, d₂) ≠ (true, false)) :
    Runs (phi .d00) (bits [.D d₁, .D d₂]) (bits [.D d₁, .D d₂])
      (preRow ⟨sTarget (digVal (d₁, d₂)), by cases d₁ <;> cases d₂ <;> decide⟩) := by
  have e : bits [Tile.Construction.Passes.Out.CarriedWord.Sym.D d₁, .D d₂] = encF (.D d₁) ++
      encF (.D d₂) := by
    simp [bits]
  rw [e, encF_D, encF_D]
  cases d₁ <;> cases d₂
  · exact Runs.append (Tile.Construction.Passes.Lift.LftCodebook.d00_digit false)
      (Tile.Construction.Passes.Lift.LftCodebook.d10_digit false)
  · exact Runs.append (Tile.Construction.Passes.Lift.LftCodebook.d00_digit false)
      (Tile.Construction.Passes.Lift.LftCodebook.d10_digit true)
  · exact absurd rfl hk
  · exact Runs.append (Tile.Construction.Passes.Lift.LftCodebook.d00_digit true)
      Tile.Construction.Passes.Lift.LftCodebook.d12_digit

theorem pre_cnts (dist : Fin 11) : ∀ (c : List (Bool × Bool)),
    Runs (preRow dist) (bits (c.map fun x => Tile.Construction.Passes.Out.CarriedWord.Sym.cnt x.1
        x.2))
      (bits (c.map fun x => Tile.Construction.Passes.Out.CarriedWord.Sym.cnt x.1 x.2)) (preRow dist)
  | [] => Runs.nil _
  | (b, a) :: c => by
      rw [List.map_cons, Tile.Construction.Select.SiteIndex.bits_cons, encF_cnt, List.append_assoc]
      exact Runs.append (Tile.Construction.Passes.Lift.LftCodebook.pre_bit dist b)
        (Runs.append (Tile.Construction.Passes.Lift.LftCodebook.pre_bit dist a) (pre_cnts dist c))

/-- `pre` skips unstarred counters, one distance step per counter. -/
theorem pre_cbs : ∀ (cs : List (List (Bool × Bool))) (i d : ℕ) (hd : d < 11)
    (hlen : cs.length ≤ d),
    Runs (preRow ⟨d, hd⟩) (bits (Tile.Construction.Passes.Out.CarriedWord.cbSyms none i cs))
      (bits (Tile.Construction.Passes.Out.CarriedWord.cbSyms none i cs))
          (preRow ⟨d - cs.length, by omega⟩)
  | [], _, d, hd, _ => by
      simp only [Tile.Construction.Passes.Out.CarriedWord.cbSyms, List.length_nil, Nat.sub_zero]
      exact Runs.nil _
  | c :: cs, i, d, hd, hlen => by
      simp only [List.length_cons] at hlen
      have hS := Tile.Construction.Passes.Lift.LftCodebook.pre_sep_nonhit ⟨d, hd⟩ (by simp; omega)
      have ih := pre_cbs cs (i + 1) (d - 1) (by omega) (by omega)
      have hcb : Tile.Construction.Passes.Out.CarriedWord.cbSyms none i (c :: cs) = .S false ::
          ((c.map fun x => Tile.Construction.Passes.Out.CarriedWord.Sym.cnt x.1 x.2) ++
              Tile.Construction.Passes.Out.CarriedWord.cbSyms none (i + 1) cs) := by
        simp [Tile.Construction.Passes.Out.CarriedWord.cbSyms]
      rw [hcb, Tile.Construction.Select.SiteIndex.bits_cons,
          Tile.Construction.Select.SiteIndex.bits_append, encF_S]
      refine Runs.state (Runs.append hS (Runs.append (pre_cnts _ c) ih)) ?_
      congr 1
      ext
      simp only [List.length_cons]
      omega

/-- `scan` reads the target counter and records a nonzero working digit. -/
theorem scan_cnts : ∀ (c : List (Bool × Bool)) (nz : Bool),
    Runs (phi (.scan false nz))
        (bits (c.map fun x => Tile.Construction.Passes.Out.CarriedWord.Sym.cnt x.1 x.2))
      (bits (c.map fun x => Tile.Construction.Passes.Out.CarriedWord.Sym.cnt x.1 x.2))
      (phi (.scan false (nz || c.any Prod.snd)))
  | [], nz => by simpa using Runs.nil (phi (.scan false nz))
  | (b, a) :: c, nz => by
      rw [List.map_cons, Tile.Construction.Select.SiteIndex.bits_cons, encF_cnt, List.append_assoc]
      have h1 := Tile.Construction.Passes.Lift.LftCodebook.scan_bit false nz b
      have h2 := Tile.Construction.Passes.Lift.LftCodebook.scan_bit true nz a
      simp only [Bool.not_false, Bool.false_and, Bool.or_false, Bool.not_true, Bool.true_and]
        at h1 h2
      refine Runs.state (Runs.append h1 (Runs.append h2 (scan_cnts c (nz || a)))) ?_
      simp only [List.any_cons, Bool.or_assoc]

/-- Symbols the `post` phase copies. -/
def Safe (s : Tile.Construction.Passes.Out.CarriedWord.Sym) : Prop := s ≠ .E ∧ s ≠ .S true

theorem post_sym (m : Bool) (s : Tile.Construction.Passes.Out.CarriedWord.Sym) (h : Safe s) :
    Runs (phi (.post m)) (encF s) (encF s) (phi (.post m)) := by
  cases s with
  | cnt b a =>
      rw [encF_cnt]
      exact Runs.append (Tile.Construction.Passes.Lift.LftCodebook.post_bit m b)
          (Tile.Construction.Passes.Lift.LftCodebook.post_bit m a)
  | S st =>
      cases st
      · rw [encF_S]; exact Tile.Construction.Passes.Lift.LftCodebook.post_separator m
      · exact absurd rfl h.2
  | P x => rw [encF_P]; exact Tile.Construction.Passes.Lift.LftCodebook.post_bit m x
  | D x => rw [encF_D]; exact Tile.Construction.Passes.Lift.LftCodebook.post_digit m x
  | E => exact absurd rfl h.1
  | B st dg => rw [encF_B]; exact Tile.Construction.Passes.Lift.LftCodebook.post_record m st dg
  | SEG l => rw [encF_SEG]; exact Tile.Construction.Passes.Lift.LftCodebook.post_segment m l
  | flag f em t => rw [encF_flag]; exact Tile.Construction.Passes.Lift.LftCodebook.post_flag m _ _ _
                      _ _

theorem post_list (m : Bool) : ∀ (l : List Tile.Construction.Passes.Out.CarriedWord.Sym),
    (∀ s ∈ l, Safe s) →
    Runs (phi (.post m)) (bits l) (bits l) (phi (.post m))
  | [], _ => Runs.nil _
  | s :: l, h => by
      rw [Tile.Construction.Select.SiteIndex.bits_cons]
      exact Runs.append (post_sym m s (h s (by simp))) (post_list m l fun x hx =>
          h x (by simp [hx]))

theorem safe_cbSyms : ∀ (i : ℕ) (cs : List (List (Bool × Bool))),
    ∀ s ∈ Tile.Construction.Passes.Out.CarriedWord.cbSyms none i cs, Safe s
  | _, [] => by simp [Tile.Construction.Passes.Out.CarriedWord.cbSyms]
  | i, c :: cs => by
      intro s hs
      simp only [Tile.Construction.Passes.Out.CarriedWord.cbSyms, List.mem_cons, List.mem_append,
          List.mem_map] at hs
      rcases hs with rfl | ⟨x, _, rfl⟩ | hs
      · exact ⟨by simp, by simp⟩
      · exact ⟨by simp, by simp⟩
      · exact safe_cbSyms (i + 1) cs s hs

theorem safe_recsFrom (c : Content) (mk : Marks) (k r : ℕ) :
    ∀ s ∈ recsFrom c mk r k, Safe s := by
  intro s hs
  have := Tile.Construction.Travel.Word.recSym_recsFrom c mk k r s hs
  refine ⟨?_, ?_⟩ <;> rintro rfl <;> exact this

/-- After the target counter: a separator, then copied symbols, then `E`. -/
theorem rest_shape (c : Content) (mk : Marks) (i : ℕ) (cs : List (List (Bool × Bool))) :
    ∃ m, Tile.Construction.Passes.Out.CarriedWord.cbSyms none i cs ++
        Tile.Construction.Chain.Word.tailSyms c mk =
      .S false :: (m ++ [.E]) ∧ ∀ s ∈ m, Safe s := by
  have htail : Tile.Construction.Chain.Word.tailSyms c mk = .S false ::
      ((Tile.Construction.Passes.Out.CarriedWord.Sym.B (decide (mk.bstar = some 0))
          (decide (mk.bdag = some 0)) ::
        recsFrom c mk 1 c.n) ++ .S false :: (c.probe.map .P ++ [.S false])) ++ [.E] := by
    simp [Tile.Construction.Chain.Word.tailSyms, postSyms]
  have hsafe : ∀ s ∈ (Tile.Construction.Passes.Out.CarriedWord.Sym.B (decide (mk.bstar = some 0))
      (decide (mk.bdag = some 0)) ::
        recsFrom c mk 1 c.n) ++ .S false :: (c.probe.map .P ++ [.S false]), Safe s := by
    intro s hs
    simp only [List.mem_append, List.mem_cons, List.mem_map, List.not_mem_nil, or_false] at hs
    rcases hs with (rfl | hs) | rfl | ⟨y, _, rfl⟩ | rfl
    · exact ⟨by simp, by simp⟩
    · exact safe_recsFrom c mk _ _ s hs
    · exact ⟨by simp, by simp⟩
    · exact ⟨by simp, by simp⟩
    · exact ⟨by simp, by simp⟩
  rw [htail]
  cases cs with
  | nil => exact ⟨_, rfl, hsafe⟩
  | cons x cs =>
      refine ⟨(x.map fun y => Tile.Construction.Passes.Out.CarriedWord.Sym.cnt y.1 y.2) ++
          Tile.Construction.Passes.Out.CarriedWord.cbSyms none (i + 1) cs ++
        (.S false :: ((Tile.Construction.Passes.Out.CarriedWord.Sym.B (decide (mk.bstar = some 0))
          (decide (mk.bdag = some 0)) :: recsFrom c mk 1 c.n) ++
            .S false :: (c.probe.map .P ++ [.S false]))), ?_, ?_⟩
      · simp [Tile.Construction.Passes.Out.CarriedWord.cbSyms]
      · intro s hs
        rcases List.mem_append.mp hs with hs | hs
        · rcases List.mem_append.mp hs with hs | hs
          · obtain ⟨y, _, rfl⟩ := List.mem_map.mp hs
            exact ⟨by simp, by simp⟩
          · exact safe_cbSyms _ _ s hs
        · rcases List.mem_cons.mp hs with rfl | hs
          · exact ⟨by simp, by simp⟩
          · exact hsafe s hs

theorem cbSyms_congr (ss ss' : Option ℕ) : ∀ (i : ℕ) (cs : List (List (Bool × Bool))),
    (∀ j, i ≤ j → j < i + cs.length → (ss = some j ↔ ss' = some j)) →
    Tile.Construction.Passes.Out.CarriedWord.cbSyms ss i cs =
        Tile.Construction.Passes.Out.CarriedWord.cbSyms ss' i cs
  | _, [], _ => rfl
  | i, c :: cs, h => by
      have h0 := h i le_rfl (by simp)
      have ih := cbSyms_congr ss ss' (i + 1) cs (fun j h1 h2 => h j (by omega) (by simp; omega))
      simp only [Tile.Construction.Passes.Out.CarriedWord.cbSyms, ih, decide_eq_decide.mpr h0]

theorem final_key (b : Bool) :
    finalKey (phi (.final b)) = some (if b then .D else .T) := by
  cases b <;> rfl

/-- **W3 (LIFT₁ word).** -/
theorem lift1_word (c : Content) (mk : Marks) (hs : mk.sstar = none)
    (hk : c.dig ≠ (true, false)) (hcb : sTarget (digVal c.dig) < c.cb.length) :
    Engine.output .lift1 (true :: bits (render c mk)) =
        true :: bits (render c { mk with sstar := some (sTarget (digVal c.dig)) }) ∧
      finalKey (Engine.finalState .lift1 (true :: bits (render c mk))) =
        some (if (c.cb.getD (sTarget (digVal c.dig)) []).any Prod.snd then .D else .T) := by
  set T := sTarget (digVal c.dig) with hT
  set ctr := c.cb.getD T [] with hctr
  have hT11 : T < 11 := by
    have key : ∀ d : Bool × Bool, d ≠ (true, false) → sTarget (digVal d) < 11 := by
      rintro ⟨_ | _, _ | _⟩ h <;> first | decide | exact absurd rfl h
    exact key c.dig hk
  have hsplit : c.cb = c.cb.take T ++ ctr :: c.cb.drop (T + 1) := by
    rw [hctr, Tile.Construction.Travel.Word.getD_eq_getElem' hcb, ← List.drop_eq_getElem_cons hcb,
      List.take_append_drop]
  have hpl : (c.cb.take T).length = T := by simp; omega
  obtain ⟨m, hm, hms⟩ := rest_shape c mk (T + 1) (c.cb.drop (T + 1))
  have hin : render c mk = [.D c.dig.1, .D c.dig.2] ++
      Tile.Construction.Passes.Out.CarriedWord.cbSyms none 0 (c.cb.take T) ++
      (.S false :: ((ctr.map fun x => Tile.Construction.Passes.Out.CarriedWord.Sym.cnt x.1 x.2) ++
          (.S false :: (m ++ [.E])))) := by
    rw [Tile.Construction.Chain.Word.render_eq, hs]
    conv_lhs => rw [hsplit]
    rw [Tile.Construction.Travel.Word.cw_cbSyms_append, hpl, ← hm]
    simp [Tile.Construction.Passes.Out.CarriedWord.cbSyms, List.append_assoc]
  have hout : render c { mk with sstar := some T } =
      [.D c.dig.1, .D c.dig.2] ++ Tile.Construction.Passes.Out.CarriedWord.cbSyms none 0
          (c.cb.take T) ++
      (.S true :: ((ctr.map fun x => Tile.Construction.Passes.Out.CarriedWord.Sym.cnt x.1 x.2) ++
          (.S false :: (m ++ [.E])))) := by
    have hts : Tile.Construction.Chain.Word.tailSyms c { mk with sstar := some T } =
        Tile.Construction.Chain.Word.tailSyms c mk := by
      simp only [Tile.Construction.Chain.Word.tailSyms, Tile.Construction.Chain.Word.recsFrom_sstar]
    rw [Tile.Construction.Chain.Word.render_eq, hts]
    change [Tile.Construction.Passes.Out.CarriedWord.Sym.D c.dig.1, .D c.dig.2] ++
        Tile.Construction.Passes.Out.CarriedWord.cbSyms (some T) 0 c.cb ++
      Tile.Construction.Chain.Word.tailSyms c mk = _
    conv_lhs => rw [hsplit]
    rw [Tile.Construction.Travel.Word.cw_cbSyms_append, hpl,
      cbSyms_congr (some T) none 0 (c.cb.take T) (fun j _ h2 => by simp; omega)]
    have hpost := cbSyms_congr (some T) none (T + 1) (c.cb.drop (T + 1))
      (fun j h1 _ => by simp; omega)
    simp only [Tile.Construction.Passes.Out.CarriedWord.cbSyms, decide_true, Nat.zero_add,
        List.append_assoc,
      List.cons_append]
    rw [hpost, hm]
  have hpre : Runs (preRow ⟨T, hT11⟩) (bits (Tile.Construction.Passes.Out.CarriedWord.cbSyms none 0
      (c.cb.take T)))
      (bits (Tile.Construction.Passes.Out.CarriedWord.cbSyms none 0 (c.cb.take T))) (preRow 0) :=
    Runs.state (pre_cbs (c.cb.take T) 0 T hT11 (by omega)) (by congr 1; ext; simp [hpl])
  have hrun := Runs.append (digits_run c.dig.1 c.dig.2 hk)
    (Runs.append hpre (Runs.append Tile.Construction.Passes.Lift.LftCodebook.pre_sep_hit
      (Runs.append (scan_cnts ctr false)
          (Runs.append (Tile.Construction.Passes.Lift.LftCodebook.scan_separator (ctr.any Prod.snd))
        (Runs.append (post_list (ctr.any Prod.snd) m hms)
            (Tile.Construction.Passes.Lift.LftCodebook.post_end _))))))
  have hrun' : Runs (phi .d00) (bits (render c mk)) (bits (render c { mk with sstar := some T }))
      (phi (.final (ctr.any Prod.snd))) := by
    convert hrun using 1
    · rw [hin]
      simp only [Tile.Construction.Select.SiteIndex.bits_append,
          Tile.Construction.Select.SiteIndex.bits_cons,
        Tile.Construction.Select.SiteIndex.bits_nil, encF_S, encF_E, List.append_assoc,
            List.append_nil]
    · rw [hout]
      simp only [Tile.Construction.Select.SiteIndex.bits_append,
          Tile.Construction.Select.SiteIndex.bits_cons,
        Tile.Construction.Select.SiteIndex.bits_nil, encF_S, encF_E, List.append_assoc,
            List.append_nil]
  have hfull : Runs initial (true :: bits (render c mk))
      (true :: bits (render c { mk with sstar := some T })) (phi (.final (ctr.any Prod.snd))) := by
    unfold Runs at hrun' ⊢
    simp only [tableRun, Tile.Construction.Passes.Lift.LftCodebook.header_facts.1,
        Tile.Construction.Passes.Lift.LftCodebook.header_facts.2.1,
      hrun']
  obtain ⟨eo, ef⟩ := engine_lift1_eq (true :: bits (render c mk))
  unfold Runs at hfull
  rw [eo, ef, hfull]
  exact ⟨rfl, final_key _⟩

/-- W3 through the route-key reader of a `lift1` piece. -/
theorem lift1_routeKey (c : Content) (mk : Marks) (hs : mk.sstar = none)
    (hk : c.dig ≠ (true, false)) (hcb : sTarget (digVal c.dig) < c.cb.length) :
    _root_.Tile.Construction.Passes.Lift.Lft1Shear.finalRouteKey
        (Engine.finalState .lift1 (true :: bits (render c mk))) =
      some (if (c.cb.getD (sTarget (digVal c.dig)) []).any Prod.snd then .D else .T) := by
  unfold _root_.Tile.Construction.Passes.Lift.Lft1Shear.finalRouteKey
  rw [(lift1_word c mk hs hk hcb).2]
  cases (c.cb.getD (sTarget (digVal c.dig)) []).any Prod.snd <;> rfl

end Tile.Construction.Passes.Lift.Word


