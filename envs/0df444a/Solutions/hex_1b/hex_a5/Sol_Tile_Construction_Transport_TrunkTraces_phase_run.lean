-- Prove2me | solution 1 for Tile.Construction.Transport.TrunkTraces.phase_run
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-11-25T04:36:48.842785+00:00
-- url     : https://prove2.me/submissions/bf13af4f-1751-4b4c-805b-0e8fa42cbbd8

import Definitions.hex_b3.hex_ea.Def_Tile_Construction_Transport_TrunkTraces

set_option autoImplicit false
set_option relaxedAutoImplicit false

-- source: Tile.Construction.Select.Side
section

set_option autoImplicit false

namespace Tile.Construction.Select.Select.BFSide

/-- Overwriting entries preserves the number of option rows. -/
theorem setRows_length (t : List (List (Bool × Nat)))
    (rows : List (Nat × List (Bool × Nat))) :
    (setRows t rows).length = t.length := by
  induction rows generalizing t with
  | nil => rfl
  | cons row rows ih =>
      change (setRows (t.set row.1 row.2) rows).length = t.length
      rw [ih, List.length_set]

/-- The side-digit changes preserve the number of rows for every base table. -/
theorem optTable_length (base : List (List (Bool × Nat))) (d : Nat) :
    (optTable base d).length = base.length := by
  simp only [optTable, setRows_length]

end Tile.Construction.Select.Select.BFSide



end

-- source: Tile.Construction.Select.Transfer
section

set_option autoImplicit false

namespace Tile.Construction.Select.TraceTable

open Tile.Construction.Select.Select

/-- `build d l` leaves exactly the elements past the first `2^d - 1`. -/
theorem build_snd_length {α : Type} : ∀ (d : ℕ) (l : List α),
    (build d l).2.length = l.length - (2 ^ d - 1)
  | 0, l => by simp [build]
  | d + 1, l => by
      have ih1 := build_snd_length d l
      have hp : 2 ^ (d + 1) = 2 * 2 ^ d := by rw [Nat.pow_succ]; omega
      have h1 : 0 < 2 ^ d := Nat.pow_pos (by decide)
      unfold build
      split
      · rename_i lt heq
        rw [heq] at ih1
        simp only [List.length_nil] at ih1 ⊢
        omega
      · rename_i lt v l2 heq
        rw [heq] at ih1
        have ih2 := build_snd_length d l2
        split
        rename_i rt l3 heq2
        rw [heq2] at ih2
        simp only [List.length_cons] at ih1 ih2 ⊢
        omega

/-- **The tree fit moves to a table with the same key table and as many rows.** -/
theorem TreeOK.of_tables {D E : Data} (h : TreeOK D) (hk : E.keyTable = D.keyTable)
    (ho : E.optTable.length = D.optTable.length) : TreeOK E := by
  unfold TreeOK at h ⊢
  obtain ⟨h1, h2⟩ := h
  refine ⟨?_, ?_⟩
  · have hl := congrArg List.length h1
    rw [build_snd_length, zipRecs_length] at hl
    apply List.eq_nil_of_length_eq_zero
    rw [build_snd_length, zipRecs_length, hk]
    exact hl
  · rw [ho, hk]
    exact h2

end Tile.Construction.Select.TraceTable

namespace Tile.Construction.Select.Select

open Tile.Construction.Passes.Out.CarriedWord

namespace Data

section WithTable

variable (D : Data) (kt : List ℕ) (ot : List (List (Bool × ℕ)))

end WithTable

namespace TablesAgree

variable {R : List ℕ} {D E : Data}

section Scan

variable {σ : Type} [DecidableEq σ]

end Scan

end TablesAgree

end Data

end Tile.Construction.Select.Select



end

-- source: Tile.Construction.Select.Certificate
section

set_option autoImplicit false

namespace Tile.Construction.Select.Select.BF

open Tile.Geometry Tile.Construction.Select.Select Tile.Construction.Select.Select.Data

theorem data_optLen : data.optTable.length = 2 * data.n := by decide +kernel

end Tile.Construction.Select.Select.BF



end

-- source: Tile.Construction.Select.BF1eCertificate
section

set_option autoImplicit false

namespace Tile.Construction.Select.Select.BF1e

open Tile.Geometry Tile.Construction.Select.Select Tile.Construction.Select.Select.Data

/-- All BF tables have the same key table. -/
theorem keyTable_eq : BF1e.keyTable = BF.keyTable := id rfl

theorem data_optLen : data.optTable.length = 2 * data.n := by
  change (BFSide.optTable BF.optTable 1).length = 2 * 2904
  rw [BFSide.optTable_length]
  exact BF.data_optLen

/-- The record tree of the BF1e table lists its states (`Tile.Construction.Select.Fast`):
the `BF` fit, with the same key table and as many rows. -/
theorem treeOK : Tile.Construction.Select.TraceTable.TreeOK data := by
  have hE := data_optLen
  have hB := BF.data_optLen
  rw [show data.n = 2904 from rfl] at hE
  rw [show BF.data.n = 2904 from rfl] at hB
  exact Tile.Construction.Select.TraceTable.TreeOK.of_tables BF.treeOK keyTable_eq (hE.trans hB.symm)

end Tile.Construction.Select.Select.BF1e



end

-- source: Tile.Construction.Select.BF0oCertificate
section

set_option autoImplicit false

namespace Tile.Construction.Select.Select.BF0o

open Tile.Geometry Tile.Construction.Select.Select Tile.Construction.Select.Select.Data

/-- The option rows of the machine table (the `BF` table). -/
theorem data_optLen : data.optTable.length = 2 * data.n := by
  change BF.optTable.length = 2 * 2904
  exact BF.data_optLen

/-- The record tree of the BF0o table lists its states (`Tile.Construction.Select.Fast`). -/
theorem treeOK : Tile.Construction.Select.TraceTable.TreeOK data := by decide +kernel

end Tile.Construction.Select.Select.BF0o



end

-- source: Tile.Construction.Select.BF2eCertificate
section

set_option autoImplicit false

namespace Tile.Construction.Select.Select.BF2e

open Tile.Geometry Tile.Construction.Select.Select Tile.Construction.Select.Select.Data

theorem data_optLen : data.optTable.length = 2 * data.n := by
  change (BFSide.optTable BF.optTable 2).length = 2 * 2904
  rw [BFSide.optTable_length]
  exact BF.data_optLen

/-- The record tree of the BF2e table lists its states (`Tile.Construction.Select.Fast`):
the `BF` fit, with the same key table and as many rows. -/
theorem treeOK : Tile.Construction.Select.TraceTable.TreeOK data := by
  have hE := data_optLen
  have hB := BF.data_optLen
  rw [show data.n = 2904 from rfl] at hE
  rw [show BF.data.n = 2904 from rfl] at hB
  exact Tile.Construction.Select.TraceTable.TreeOK.of_tables BF.treeOK keyTable_eq (hE.trans hB.symm)

end Tile.Construction.Select.Select.BF2e



end

-- source: Tile.Construction.Select.BF3eCertificate
section

set_option autoImplicit false

namespace Tile.Construction.Select.Select.BF3e

open Tile.Geometry Tile.Construction.Select.Select Tile.Construction.Select.Select.Data

/-- All BF tables have the same key table. -/
theorem keyTable_eq : BF3e.keyTable = BF.keyTable := id rfl

theorem data_optLen : data.optTable.length = 2 * data.n := by
  change (BFSide.optTable BF.optTable 3).length = 2 * 2904
  rw [BFSide.optTable_length]
  exact BF.data_optLen

/-- The record tree of the BF3e table lists its states (`Tile.Construction.Select.Fast`):
the `BF` fit, with the same key table and as many rows. -/
theorem treeOK : Tile.Construction.Select.TraceTable.TreeOK data := by
  have hE := data_optLen
  have hB := BF.data_optLen
  rw [show data.n = 2904 from rfl] at hE
  rw [show BF.data.n = 2904 from rfl] at hB
  exact Tile.Construction.Select.TraceTable.TreeOK.of_tables BF.treeOK keyTable_eq (hE.trans hB.symm)

end Tile.Construction.Select.Select.BF3e



end

-- source: Tile.Construction.Select.BF1oCertificate
section

set_option autoImplicit false

namespace Tile.Construction.Select.Select.BF1o

open Tile.Geometry Tile.Construction.Select.Select Tile.Construction.Select.Select.Data

/-- All BF tables have the same key table. -/
theorem keyTable_eq : BF1o.keyTable = BF0o.keyTable := id rfl

theorem data_optLen : data.optTable.length = 2 * data.n := by
  change (BFSide.optTable BF0o.optTable 1).length = 2 * 2904
  rw [BFSide.optTable_length]
  exact BF0o.data_optLen

/-- The record tree of the BF1o table lists its states (`Tile.Construction.Select.Fast`):
the `BF0o` fit, with the same key table and as many rows. -/
theorem treeOK : Tile.Construction.Select.TraceTable.TreeOK data := by
  have hE := data_optLen
  have hB := BF0o.data_optLen
  rw [show data.n = 2904 from rfl] at hE
  rw [show BF0o.data.n = 2904 from rfl] at hB
  exact Tile.Construction.Select.TraceTable.TreeOK.of_tables BF0o.treeOK keyTable_eq (hE.trans hB.symm)

end Tile.Construction.Select.Select.BF1o



end

-- source: Tile.Construction.Select.BF2oCertificate
section

set_option autoImplicit false

namespace Tile.Construction.Select.Select.BF2o

open Tile.Geometry Tile.Construction.Select.Select Tile.Construction.Select.Select.Data

theorem data_optLen : data.optTable.length = 2 * data.n := by
  change (BFSide.optTable BF0o.optTable 2).length = 2 * 2904
  rw [BFSide.optTable_length]
  exact BF0o.data_optLen

/-- The record tree of the BF2o table lists its states (`Tile.Construction.Select.Fast`):
the `BF0o` fit, with the same key table and as many rows. -/
theorem treeOK : Tile.Construction.Select.TraceTable.TreeOK data := by
  have hE := data_optLen
  have hB := BF0o.data_optLen
  rw [show data.n = 2904 from rfl] at hE
  rw [show BF0o.data.n = 2904 from rfl] at hB
  exact Tile.Construction.Select.TraceTable.TreeOK.of_tables BF0o.treeOK keyTable_eq (hE.trans hB.symm)

end Tile.Construction.Select.Select.BF2o



end

-- source: Tile.Construction.Select.BF3oCertificate
section

set_option autoImplicit false

namespace Tile.Construction.Select.Select.BF3o

open Tile.Geometry Tile.Construction.Select.Select Tile.Construction.Select.Select.Data

/-- All BF tables have the same key table. -/
theorem keyTable_eq : BF3o.keyTable = BF0o.keyTable := id rfl

theorem data_optLen : data.optTable.length = 2 * data.n := by
  change (BFSide.optTable BF0o.optTable 3).length = 2 * 2904
  rw [BFSide.optTable_length]
  exact BF0o.data_optLen

/-- The record tree of the BF3o table lists its states (`Tile.Construction.Select.Fast`):
the `BF0o` fit, with the same key table and as many rows. -/
theorem treeOK : Tile.Construction.Select.TraceTable.TreeOK data := by
  have hE := data_optLen
  have hB := BF0o.data_optLen
  rw [show data.n = 2904 from rfl] at hE
  rw [show BF0o.data.n = 2904 from rfl] at hB
  exact Tile.Construction.Select.TraceTable.TreeOK.of_tables BF0o.treeOK keyTable_eq (hE.trans hB.symm)

end Tile.Construction.Select.Select.BF3o



end

-- source: Tile.Construction.Select.BF1eInstance
section

set_option autoImplicit false

namespace Tile.Construction.Select.Select.BF1e

open Tile.ATAM Tile.Geometry Tile.Construction.Passes.Choice

open Tile.Construction.Select.Select

open Tile.Construction.Passes.Out.CarriedWord

/-- **The BF1e machine table agrees with the `BF` table outside `diffStates`.** -/
theorem tables_agree : Data.TablesAgree diffStates BF.data data :=
  Data.TablesAgree.of_check (by decide) (by decide +kernel)
    BF1e.keyTable_eq.symm
    (show [BF.keyALIGN, BF.keyFUP, BF.keyPACE, BF.keyBterm] =
      [BF1e.keyALIGN, BF1e.keyFUP, BF1e.keyPACE, BF1e.keyBterm] from rfl)

end Tile.Construction.Select.Select.BF1e



end

-- source: Tile.Construction.Select.BF1oInstance
section

set_option autoImplicit false

namespace Tile.Construction.Select.Select.BF1o

open Tile.ATAM Tile.Geometry Tile.Construction.Passes.Choice

open Tile.Construction.Select.Select

open Tile.Construction.Passes.Out.CarriedWord

/-- **The BF1o machine table agrees with the `BF` table outside `diffStates`.** -/
theorem tables_agree : Data.TablesAgree diffStates BF.data data :=
  Data.TablesAgree.of_check (by decide) (by decide +kernel)
    BF1o.keyTable_eq.symm
    (show [BF.keyALIGN, BF.keyFUP, BF.keyPACE, BF.keyBterm] =
      [BF1o.keyALIGN, BF1o.keyFUP, BF1o.keyPACE, BF1o.keyBterm] from rfl)

end Tile.Construction.Select.Select.BF1o



end

-- source: Tile.Construction.Select.BF3oInstance
section

set_option autoImplicit false

namespace Tile.Construction.Select.Select.BF3o

open Tile.ATAM Tile.Geometry Tile.Construction.Passes.Choice

open Tile.Construction.Select.Select

open Tile.Construction.Passes.Out.CarriedWord

/-- **The BF3o machine table agrees with the `BF` table outside `diffStates`.** -/
theorem tables_agree : Data.TablesAgree diffStates BF.data data :=
  Data.TablesAgree.of_check (by decide) (by decide +kernel)
    BF3o.keyTable_eq.symm
    (show [BF.keyALIGN, BF.keyFUP, BF.keyPACE, BF.keyBterm] =
      [BF3o.keyALIGN, BF3o.keyFUP, BF3o.keyPACE, BF3o.keyBterm] from rfl)

end Tile.Construction.Select.Select.BF3o



end

-- source: Tile.Construction.Select.BF3eInstance
section

set_option autoImplicit false

namespace Tile.Construction.Select.Select.BF3e

open Tile.ATAM Tile.Geometry Tile.Construction.Passes.Choice

open Tile.Construction.Select.Select

open Tile.Construction.Passes.Out.CarriedWord

/-- **The BF3e machine table agrees with the `BF` table outside `diffStates`.** -/
theorem tables_agree : Data.TablesAgree diffStates BF.data data :=
  Data.TablesAgree.of_check (by decide) (by decide +kernel)
    BF3e.keyTable_eq.symm
    (show [BF.keyALIGN, BF.keyFUP, BF.keyPACE, BF.keyBterm] =
      [BF3e.keyALIGN, BF3e.keyFUP, BF3e.keyPACE, BF3e.keyBterm] from rfl)

end Tile.Construction.Select.Select.BF3e



end

-- source: Tile.Construction.Select.TraceTable
section

set_option autoImplicit false

namespace Tile.Construction.Select.TraceTable

open Tile.Construction.Select.Select

open Tile.Construction.Passes.Out.CarriedWord (Sym)

open Tile.Checker.IndexTree

/-- The tree fits of the even tables are the certificate modules' `treeOK` (side `0` a kernel
walk, sides `1`-`3` by `TreeOK.of_tables`, `Tile.Construction.Select.Transfer`). -/
theorem treeOK_BF : TreeOK BF.data := BF.treeOK

theorem treeOK_BF1e : TreeOK BF1e.data := BF1e.treeOK

theorem treeOK_BF2e : TreeOK BF2e.data := BF2e.treeOK

theorem treeOK_BF3e : TreeOK BF3e.data := BF3e.treeOK

end Tile.Construction.Select.TraceTable



end

-- source: Tile.Construction.Passes.Out.PrefixEffectBF
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Out.PrefixEffectBF

open Tile.Construction.Select.Select

open Tile.Construction.Passes.Out.PrefixEffect

open Tile.Construction.Select.TraceTable (recTree TreeOK)

/-- The tree fits of the odd tables are the certificate modules' `treeOK`. -/
theorem treeOK_BF0o : TreeOK BF0o.data := BF0o.treeOK

theorem treeOK_BF1o : TreeOK BF1o.data := BF1o.treeOK

theorem treeOK_BF2o : TreeOK BF2o.data := BF2o.treeOK

theorem treeOK_BF3o : TreeOK BF3o.data := BF3o.treeOK

end Tile.Construction.Passes.Out.PrefixEffectBF



end

-- source: Tile.Construction.Transport.TrunkTraces
section

set_option autoImplicit false

namespace Tile.Construction.Transport.TrunkTraces

open Tile.Construction.Select.Select

open Tile.Construction.Passes.Out.CarriedWord

open Tile.Construction.Select.PrefixEffect (OutputPath)

open Tile.Construction.Passes.Out.PrefixEffect (SameMachine lift lift_cons lift_nil lift_append bitsF_eq_lift pick_false)

open Tile.Construction.Select.TraceTable (Rec recTree keyT optsT TreeOK keyT_eq optsT_eq)

open Tile.Construction.Passes.Out.OutgoingSource (cbpData CbpColumn)

open Tile.Construction.Passes.Out.OutgoingSource.Dispatch (CbpExit Root keyId SourcePiece PieceJoin)

theorem scanRunT_sound (D : Data) (hT : TreeOK D) :
    ∀ (l : List Bool) (s : Nat), scanRunT (recTree D) D.n s l = true → ScanRun D s l
  | [], _, _ => trivial
  | b :: bs, s, h => by
    simp only [scanRunT, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨⟨hn, hk⟩, he⟩, hr⟩ := h
    rw [keyT_eq D hT] at hk
    rw [optsT_eq D hT] at he hr
    rw [← pick_false] at hr
    refine ⟨hn, hk, ?_, scanRunT_sound D hT bs _ hr⟩
    intro h0
    rw [h0] at he
    simp at he

section Generic

variable {σ : Type} [DecidableEq σ]

theorem code_scan (D : Data) (hT : TreeOK D) (step : σ → Sym → Sym × σ) (adm : σ → Sym → Bool)
    (alpha : List Sym) {ct : List (σ × ℕ)}
    (h1 : D.scanCheckB step adm alpha ct = true)
    (h2 : codeScanB adm alpha (recTree D) D.n ct = true) :
    ∀ (w : List Sym) (q : σ) (c : ℕ), (∀ s ∈ w, s ∈ alpha) → AdmRun step adm q w →
      lookupCode ct q = some c → ScanRun D c (w.flatMap encF) := by
  intro w
  induction w with
  | nil => intro _ _ _ _ _; trivial
  | cons s w ih =>
    intro q c hw hadm hc
    have hs : s ∈ alpha := hw s (List.mem_cons_self ..)
    obtain ⟨c1, hc1, hsc⟩ := D.scanCheck_sound step adm alpha h1 hc hs hadm.1
    have hx := List.all_eq_true.mp (List.all_eq_true.mp h2 _ (mem_of_lookupCode hc)) s hs
    simp only [hadm.1, Bool.not_true, Bool.false_or] at hx
    have hhead := scanRunT_sound D hT _ _ hx
    have hlast : (D.tableScan c (lift (encF s))).1 = c1 := by
      have : lift (encF s) = symBitsF s := rfl
      rw [this, hsc]
    rw [List.flatMap_cons, scanRun_append, hlast]
    exact ⟨hhead, ih (step q s).2 c1 (fun x hx => hw x (List.mem_cons_of_mem _ hx)) hadm.2 hc1⟩

/-- **A wrapped pass is a scan run**: the header bit, an admissible word the grammar accepts
into its final phase, and `E`. -/
theorem wrapped_scanRun (D : Data) (hT : TreeOK D) (step : σ → Sym → Sym × σ)
    (adm : σ → Sym → Bool) (alpha : List Sym) {ct : List ((Ph × σ) × ℕ)} {start : ℕ} {q0 : σ}
    (h1 : D.scanCheckB (gstep step) (admG adm) alpha ct = true)
    (h3 : D.headerScanCheckB ct start (ph0, q0) = true)
    (hs : codeScanB (admG adm) alpha (recTree D) D.n ct = true)
    (he : codeEndB finG (recTree D) D.n ct = true)
    (hh : scanRunT (recTree D) D.n start [true] = true)
    (body : List Sym) (hb : ∀ s ∈ body, s ∈ alpha) (hph : PhRun ph0 body)
    (hfin : body.foldl phStep ph0 = phFin) (hadm : AdmRun step adm q0 body) :
    ScanRun D start (true :: (body.flatMap encF ++ encF Sym.E)) := by
  unfold Data.headerScanCheckB at h3
  simp only [Bool.and_eq_true, beq_iff_eq] at h3
  obtain ⟨-, hc0⟩ := h3
  have hadmG := admRun_gstep step adm body ph0 q0 hph hadm
  have hbody := code_scan D hT (gstep step) (admG adm) alpha h1 hs body (ph0, q0) _ hb hadmG hc0
  obtain ⟨cf, hcf, hscan⟩ := D.table_scan (gstep step) (admG adm) alpha h1 body (ph0, q0) _ hb
    hadmG hc0
  rw [scan_gstep, hfin] at hcf
  have hx := List.all_eq_true.mp he _ (mem_of_lookupCode hcf)
  simp only [finG, decide_true, Bool.not_true, Bool.false_or] at hx
  have hE := scanRunT_sound D hT _ _ hx
  obtain ⟨hn, hk, hne, -⟩ := scanRunT_sound D hT [true] start hh
  refine ⟨hn, hk, hne, ?_⟩
  rw [scanRun_append]
  refine ⟨hbody, ?_⟩
  have hlast : (D.tableScan (D.pick start true false).2 (lift (body.flatMap encF))).1 = cf := by
    rw [← bitsF_eq_lift, hscan]
  rw [hlast]
  exact hE

end Generic

theorem bits_render (c : Content) (mk : Marks) :
    Tile.Construction.Select.SiteIndex.bits (render c mk) = (rowF c mk).flatMap encF ++
        encF Sym.E := by
  rw [render_eq_rowF]
  simp [Tile.Construction.Select.SiteIndex.bits]

/-- **Soundness**: on every stage word of every framed content, the scan from the phase
start is a scan run. -/
theorem phase_scanRun (T : BFTable) (hT : TreeOK T.data) (h : phaseCheck (recTree T.data) T = true)
    (c : Content) (hc : Framed c) (lv : ℕ × Fin 4) (j i : ℕ) :
    ScanRun T.data (T.phaseStart j i).val
      (true :: Tile.Construction.Select.SiteIndex.bits (render c (stage lv j c.n i))) := by
  unfold phaseCheck at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨ha, hp⟩, has⟩, hae⟩, hps⟩, hpe⟩ := h
  obtain ⟨hph, hfin⟩ := render_phRun c hc (stage lv j c.n i) (BF.stage_sstar _ j c.n i)
  rw [bits_render]
  by_cases hij : i ≤ j
  · simp only [BFTable.phaseStart, hij, if_true]
    exact wrapped_scanRun T.data hT alignStep alignAdm alignAlphabet T.align_scan T.align_header
      has hae ha _ (rowF_align c _ (BF.stage_sstar _ j c.n i) (BF.stage_bdag_align _ j c.n i hij))
      hph hfin (admRun_rowF_align c _)
  · simp only [BFTable.phaseStart, hij, if_false]
    exact wrapped_scanRun T.data hT paceStep paceAdm paceAlphabet T.pace_scan T.pace_header
      hps hpe hp _ (rowF_pace c _ (BF.stage_sstar _ j c.n i)) hph hfin (admRun_rowF_pace c _)

open Tile.Construction.Align.Chain (sideTable phaseT)

theorem sideTable_treeOK (side : Fin 4) (odd : Bool) : TreeOK (sideTable side odd).data := by
  fin_cases side <;> cases odd
  exacts [Tile.Construction.Select.TraceTable.treeOK_BF,
      Tile.Construction.Passes.Out.PrefixEffectBF.treeOK_BF0o,
    Tile.Construction.Select.TraceTable.treeOK_BF1e,
        Tile.Construction.Passes.Out.PrefixEffectBF.treeOK_BF1o,
    Tile.Construction.Select.TraceTable.treeOK_BF2e,
        Tile.Construction.Passes.Out.PrefixEffectBF.treeOK_BF2o,
    Tile.Construction.Select.TraceTable.treeOK_BF3e,
        Tile.Construction.Passes.Out.PrefixEffectBF.treeOK_BF3o]

theorem check_0e : phaseCheck (recTree BF.data) (sideTable 0 false) = true := by decide +kernel

/-- A scan run from a state outside `R` is a scan run of every table that agrees with it
outside `R` (`Data.TablesAgree`: same options outside `R`, targets outside `R`, same keys). -/
theorem scanRun_transfer {R : List ℕ} {D E : Data} (h : Data.TablesAgree R D E)
    (hn : D.n = E.n) : ∀ (w : List Bool) (s : ℕ), R.contains s = false →
      ScanRun D s w → ScanRun E s w
  | [], _, _, _ => trivial
  | b :: w, s, hs, hr => by
    simp only [ScanRun] at hr ⊢
    obtain ⟨h1, h2, h3, h4⟩ := hr
    have hk : D.keyOf s = E.keyOf s := by
      unfold Data.keyOf
      rw [h.keys]
    have hp : D.pick s b false = E.pick s b false := by rw [h.pick hs]
    refine ⟨by rw [← hn]; exact h1, by rw [← hk]; exact h2,
      by rw [← h.opts s hs b]; exact h3, ?_⟩
    rw [← hp]
    exact scanRun_transfer h hn w _ (h.pick_target hs b false) h4

theorem phaseStart_val (T : BFTable) (j i : ℕ) :
    (T.phaseStart j i).val = if i ≤ j then T.alignStart else T.paceStart := by
  unfold BFTable.phaseStart
  split_ifs <;> rfl

/-- Every installed table agrees with `BF` outside a list `R` of states (the states that can
reach a side row, `diffStates`), which holds neither phase start, and has the phase starts
`0` (ALIGN) and `2` (PACE). -/
theorem sideTable_agree (side : Fin 4) (odd : Bool) :
    ∃ R : List ℕ, Data.TablesAgree R BF.data (sideTable side odd).data ∧
      R.contains 2 = false ∧ BF.data.n = (sideTable side odd).data.n ∧
      (sideTable side odd).alignStart = 0 ∧ (sideTable side odd).paceStart = 2 := by
  fin_cases side <;> cases odd
  · exact ⟨[], Data.TablesAgree.of_eq rfl rfl rfl, rfl, rfl, rfl, rfl⟩
  · exact ⟨_, BF0o.tables_agree, by decide, rfl, rfl, rfl⟩
  · exact ⟨_, BF1e.tables_agree, by decide, rfl, rfl, rfl⟩
  · exact ⟨_, BF1o.tables_agree, by decide, rfl, rfl, rfl⟩
  · exact ⟨_, BF2e.tables_agree, by decide, rfl, rfl, rfl⟩
  · exact ⟨_, BF2o.tables_agree, by decide, rfl, rfl, rfl⟩
  · exact ⟨_, BF3e.tables_agree, by decide, rfl, rfl, rfl⟩
  · exact ⟨_, BF3o.tables_agree, by decide, rfl, rfl, rfl⟩

/-- **Soundness on every installed table**: the side-`0` check (`check_0e`), carried to the seven
sibling tables by `scanRun_transfer` (the ALIGN and PACE runs start outside the side rows). -/
theorem sideTable_scanRun (side : Fin 4) (odd : Bool) (c : Content) (hc : Framed c)
    (lv : ℕ × Fin 4) (j i : ℕ) :
    ScanRun (sideTable side odd).data ((sideTable side odd).phaseStart j i).val
      (true :: Tile.Construction.Select.SiteIndex.bits (render c (stage lv j c.n i))) := by
  obtain ⟨R, hR, h2, hn, ha, hp⟩ := sideTable_agree side odd
  have h0 : ScanRun BF.data ((sideTable 0 false).phaseStart j i).val
      (true :: Tile.Construction.Select.SiteIndex.bits (render c (stage lv j c.n i))) :=
    phase_scanRun (sideTable 0 false) (sideTable_treeOK 0 false) check_0e c hc lv j i
  have ha0 : (sideTable 0 false).alignStart = 0 := rfl
  have hp0 : (sideTable 0 false).paceStart = 2 := rfl
  rw [phaseStart_val, ha0, hp0] at h0
  rw [phaseStart_val, ha, hp]
  refine scanRun_transfer hR hn _ _ ?_ h0
  split
  · exact hR.zero
  · exact h2

section Columns

variable {side : Fin 4} {odd : Bool} {D : Data}

end Columns

section Root

variable (root : Root)

/-- The scan of every phase word of a root is a scan run of its table. -/
theorem phase_run_proof (phase : Fin (root.content.n + 1)) :
    ScanRun (sideTable root.side (root.phaseParity phase.val)).data (root.phaseStart phase.val)
      (root.phaseWord phase.val).bits :=
  sideTable_scanRun root.side (root.phaseParity phase.val) root.content root.framed root.live
    root.chosen.val phase.val

end Root

end Tile.Construction.Transport.TrunkTraces



end

section
open Tile in
open Tile.Construction in
open Tile.Construction.Transport in
open Tile.Construction.Transport.TrunkTraces in
open Tile.Construction.Select.Select in
open Tile.Construction.Passes.Out.CarriedWord in
open Tile.Construction.Select.PrefixEffect (OutputPath) in
open Tile.Construction.Passes.Out.PrefixEffect (SameMachine lift lift_cons lift_nil lift_append bitsF_eq_lift pick_false) in
open Tile.Construction.Select.TraceTable (Rec recTree keyT optsT TreeOK keyT_eq optsT_eq) in
open Tile.Construction.Passes.Out.OutgoingSource (cbpData CbpColumn) in
open Tile.Construction.Passes.Out.OutgoingSource.Dispatch (CbpExit Root keyId SourcePiece PieceJoin) in
open Tile.Construction.Align.Chain (sideTable phaseT) in
theorem solution :
    ∀ (root : Root) (phase : Fin (root.content.n + 1)),
    ScanRun (sideTable root.side (root.phaseParity phase.val)).data (root.phaseStart phase.val)
      (root.phaseWord phase.val).bits :=
  @Tile.Construction.Transport.TrunkTraces.phase_run_proof
end
