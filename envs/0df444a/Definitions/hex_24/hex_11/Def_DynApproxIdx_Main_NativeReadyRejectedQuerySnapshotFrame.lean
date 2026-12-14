-- Prove2me | Definitions.hex_24.hex_11.Def_DynApproxIdx_Main_NativeReadyRejectedQuerySnapshotFrame
-- name    : DynApproxIdx_Main_NativeReadyRejectedQuerySnapshotFrame
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-13T23:16:54.796002+00:00
-- url     : https://prove2.me/theorems/24119763-785d-5beb-9a5b-7e443bdd61ec
-- title:
--   Framed snapshot input from a ready rejected-query image
-- statement:
--   A ready rejected-query fallback image can supply the snapshot callback when the candidate memory agrees with that image on the raw-tree and inverse-map cells. The agreement is required outside the pattern buffer, which may be overwritten while the snapshot is formed.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, Sections 3 and 9.

import Definitions.hex_ce.hex_97.Def_DynApproxIdx_Main_NativeReadyRejectedQuery
import Definitions.hex_29.hex_3d.Def_DynApproxIdx_Main_NativeSnapshotFallback

namespace DynApproxIdx.Main.NativeReadyRejectedQuerySnapshotFrame
open RangeTree.RAM SignatureArena
open NativeReadyRejectedQuery (Input)
open NativeSnapshotFallback (Input)
open NativeRawSearch (Args)
open NativeNumericFormation (wordsAt)
open NativeEnterRejectedMode (pattern snapshot scratch)

def Spec : Prop :=
  ∀ (R U B top inv root k : ℕ) (x : Option Bin) (names : List ParseSymbol)
    (P T tail : List ℕ) (κ : QKind) (s : NatState),
    NativeReadyRejectedQuery.Input R U B top inv root k x names P T tail κ s →
    ∀u, Args u k P.length T.length (reportingKind κ) → u.mem 16=pattern U inv →
      u.mem 17=snapshot U inv → u.mem 37=scratch U inv → u.mem 40=root → u.mem 48=inv →
      u.mem 31=(if ShortWindow.canEdit κ then 1 else 0) → wordsAt u.mem (pattern U inv) P →
      (∀j,128≤j → (j<pattern U inv ∨ pattern U inv+P.length≤j) → u.mem j=s.mem j) →
      NativeSnapshotFallback.Input R B top root inv (pattern U inv) (snapshot U inv)
        (scratch U inv) k x names P T κ u
end DynApproxIdx.Main.NativeReadyRejectedQuerySnapshotFrame


