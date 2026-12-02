-- Prove2me | Definitions.hex_70.hex_09.Def_sudoku16_xor_84_normalized_case
-- name    : sudoku16_xor_84_normalized_case
-- status  : Definition
-- author  : @Gonçalo Perdigão
-- created : 2026-12-02T12:10:10.061159+00:00
-- url     : https://prove2.me/theorems/7009e37d-b6f5-5ef0-a800-566c73a26b4b
-- title:
--   The 71 normalized cases for 84 clues in XOR Sudoku
-- statement:
--   This predicate specifies the seventy-one branches in the short-change classification of 84 clues on the 16 × 16 XOR Sudoku grid. Indices 0–59 are the unrestricted normalized panel weights, indices 60–62 impose the surviving opposite-panel weights, and indices 63–70 specify which opposite panels carry six clues in the last weight case.
-- source:
--   https://prove2.me/theorems/e6933917-e0d4-51ff-9c47-35a475f74331

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.List.Count
import Mathlib.Data.Nat.BitIndices
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 8192
namespace Xor84PublicCases
namespace Sudoku81
abbrev Q := Fin 4

abbrev Cell := Q × Q × Q × Q

def xor4 (x y : Q) : Q := ⟨(x.val ^^^ y.val) % 4, Nat.mod_lt _ (by decide)⟩

end Sudoku81

namespace Sudoku81
abbrev Pair := Q × Q

def slot (second : Bool) (key t : Pair) : Cell :=
  if second then (key.1,t.1,t.2,key.2) else (t.1,key.1,key.2,t.2)

def selected (clues : Finset Cell) (second : Bool) (key : Pair) : Finset Pair :=
  Finset.univ.filter fun t => slot second key t ∈ clues

end Sudoku81

namespace Sudoku81
def pairIndex (p : Pair) : Nat := 4 * p.1.val + p.2.val

end Sudoku81

namespace Sudoku81
def canonical : Nat := 33091

def fromCode (n : Nat) (i : Q) : Q := ⟨(n >>> (2*i.val))%4, Nat.mod_lt _ (by decide)⟩

end Sudoku81

namespace Xor84Incidence
open Sudoku81
def idx (p : Cell) := 64*p.1.val+16*p.2.1.val+4*p.2.2.1.val+p.2.2.2.val

def shift (p t : Cell) : Cell := (xor4 p.1 t.1,xor4 p.2.1 t.2.1,
  xor4 p.2.2.1 t.2.2.1,xor4 p.2.2.2 t.2.2.2)

end Xor84Incidence

namespace Xor84ShortPanel
open Sudoku81 Xor84Incidence
abbrev shortMasks : List Nat := [0x30000000000000003,0x500000000000000000000000000000005,0x9000000000000000000000000000000000000000000000009,0x110011,0x10100000101,0x1001000000001001,0x2100120000000000120021,0x41001400000000000000000000000000140041,0x810018000000000000000000000000000000000000000000180081,0x201000001020000010200000201,0x4010000010400000000000000000000010400000401,0x80100000108000000000000000000000000000000000000010800000801,0x20010000000010021002000000002001,0x400100000000100400000000000000001004000000004001,0x8001000000001008000000000000000000000000000000001008000000008001,0xb000000000000000e000000000000000d0000000000000007,0xd000000000000000b000000000000000e0000000000000007,0x3100320000000000230013,0x301000003020000020300000103,0x30010000000030022003000000001003,0x51005400000000000000000000000000450015,0x5010000050400000000000000000000040500000105,0x500100000000500400000000000000004005000000001005,0x910098000000000000000000000000000000000000000000890019,0x90100000908000000000000000000000000000000000000080900000109,0x9001000000009008000000000000000000000000000000008009000000001009,0x1011111011010111,0x1101101111100111]

def Hits (s : Finset Cell) : Prop := ∀ m ∈ shortMasks, ∀ t : Cell,
  ∃ p ∈ s, m.testBit (idx (shift p t)) = true

end Xor84ShortPanel

namespace Xor84Global
open Sudoku81
def pair (i : Nat) : Pair :=
  (⟨(i/4)%4,Nat.mod_lt _ (by decide)⟩,⟨i%4,Nat.mod_lt _ (by decide)⟩)

private def word (i : Nat) : Nat := (if i < 48 then (if i < 24 then (if i < 12 then (if i < 6 then (if i < 3 then (if i < 1 then 0xe4e4e4 else (if i < 2 then 0xb1b1e4 else 0x4e4ee4)) else (if i < 4 then 0x1b1be4 else (if i < 5 then 0xb1e4b1 else 0xe4b1b1))) else (if i < 9 then (if i < 7 then 0x1b4eb1 else (if i < 8 then 0x4e1bb1 else 0x4ee44e)) else (if i < 10 then 0x1bb14e else (if i < 11 then 0xe44e4e else 0xb11b4e)))) else (if i < 18 then (if i < 15 then (if i < 13 then 0x1be41b else (if i < 14 then 0x4eb11b else 0xb14e1b)) else (if i < 16 then 0xe41b1b else (if i < 17 then 0xb4b4b4 else 0xe1e1b4))) else (if i < 21 then (if i < 19 then 0x1e1eb4 else (if i < 20 then 0x4b4bb4 else 0xe1b4e1)) else (if i < 22 then 0xb4e1e1 else (if i < 23 then 0x4b1ee1 else 0x1e4be1))))) else (if i < 36 then (if i < 30 then (if i < 27 then (if i < 25 then 0x1eb41e else (if i < 26 then 0x4be11e else 0xb41e1e)) else (if i < 28 then 0xe14b1e else (if i < 29 then 0x4bb44b else 0x1ee14b))) else (if i < 33 then (if i < 31 then 0xe11e4b else (if i < 32 then 0xb44b4b else 0xd8d8d8)) else (if i < 34 then 0x8d8dd8 else (if i < 35 then 0x7272d8 else 0x2727d8)))) else (if i < 42 then (if i < 39 then (if i < 37 then 0x8dd88d else (if i < 38 then 0xd88d8d else 0x27728d)) else (if i < 40 then 0x72278d else (if i < 41 then 0x72d872 else 0x278d72))) else (if i < 45 then (if i < 43 then 0xd87272 else (if i < 44 then 0x8d2772 else 0x27d827)) else (if i < 46 then 0x728d27 else (if i < 47 then 0x8d7227 else 0xd82727)))))) else (if i < 72 then (if i < 60 then (if i < 54 then (if i < 51 then (if i < 49 then 0x787878 else (if i < 50 then 0x2d2d78 else 0xd2d278)) else (if i < 52 then 0x878778 else (if i < 53 then 0x2d782d else 0x782d2d))) else (if i < 57 then (if i < 55 then 0x87d22d else (if i < 56 then 0xd2872d else 0xd278d2)) else (if i < 58 then 0x872dd2 else (if i < 59 then 0x78d2d2 else 0x2d87d2)))) else (if i < 66 then (if i < 63 then (if i < 61 then 0x877887 else (if i < 62 then 0xd22d87 else 0x2dd287)) else (if i < 64 then 0x788787 else (if i < 65 then 0x9c9c9c else 0xc9c99c))) else (if i < 69 then (if i < 67 then 0x36369c else (if i < 68 then 0x63639c else 0xc99cc9)) else (if i < 70 then 0x9cc9c9 else (if i < 71 then 0x6336c9 else 0x3663c9))))) else (if i < 84 then (if i < 78 then (if i < 75 then (if i < 73 then 0x369c36 else (if i < 74 then 0x63c936 else 0x9c3636)) else (if i < 76 then 0xc96336 else (if i < 77 then 0x639c63 else 0x36c963))) else (if i < 81 then (if i < 79 then 0xc93663 else (if i < 80 then 0x9c6363 else 0x6c6c6c)) else (if i < 82 then 0x39396c else (if i < 83 then 0xc6c66c else 0x93936c)))) else (if i < 90 then (if i < 87 then (if i < 85 then 0x396c39 else (if i < 86 then 0x6c3939 else 0x93c639)) else (if i < 88 then 0xc69339 else (if i < 89 then 0xc66cc6 else 0x9339c6))) else (if i < 93 then (if i < 91 then 0x6cc6c6 else (if i < 92 then 0x3993c6 else 0x936c93)) else (if i < 94 then 0xc63993 else (if i < 95 then 0x39c693 else 0x6c9393)))))))

private def marksWord (i : Nat) : Nat := (if i < 32 then (if i < 16 then (if i < 8 then (if i < 4 then (if i < 2 then (if i < 1 then 0x3210 else 0x4210) else (if i < 3 then 0x6210 else 0x7210)) else (if i < 6 then (if i < 5 then 0x2210 else 0x5410) else (if i < 7 then 0x6410 else 0x8410))) else (if i < 12 then (if i < 10 then (if i < 9 then 0x9410 else 0xa410) else (if i < 11 then 0xb410 else 0x4410)) else (if i < 14 then (if i < 13 then 0x7610 else 0x8610) else (if i < 15 then 0x9610 else 0xa610)))) else (if i < 24 then (if i < 20 then (if i < 18 then (if i < 17 then 0xb610 else 0x6610) else (if i < 19 then 0x9810 else 0xb810)) else (if i < 22 then (if i < 21 then 0xc810 else 0xd810) else (if i < 23 then 0xe810 else 0xf810))) else (if i < 28 then (if i < 26 then (if i < 25 then 0x8810 else 0xba10) else (if i < 27 then 0xea10 else 0xfa10)) else (if i < 30 then (if i < 29 then 0xaa10 else 0x4110) else (if i < 31 then 0x5110 else 0x6110))))) else (if i < 48 then (if i < 40 then (if i < 36 then (if i < 34 then (if i < 33 then 0x8110 else 0x9110) else (if i < 35 then 0xa110 else 0xb110)) else (if i < 38 then (if i < 37 then 0x1110 else 0xc840) else (if i < 39 then 0xd840 else 0x8840))) else (if i < 44 then (if i < 42 then (if i < 41 then 0xd940 else 0xe940) else (if i < 43 then 0x9940 else 0xea40)) else (if i < 46 then (if i < 45 then 0xfa40 else 0xaa40) else (if i < 47 then 0x9440 else 0xa440)))) else (if i < 56 then (if i < 52 then (if i < 50 then (if i < 49 then 0xb440 else 0x4440) else (if i < 51 then 0xfa50 else 0xaa50)) else (if i < 54 then (if i < 53 then 0xeb50 else 0xbb50) else (if i < 55 then 0xb550 else 0x5550))) else (if i < 60 then (if i < 58 then (if i < 57 then 0xdb60 else 0xbb60) else (if i < 59 then 0x6660 else 0x1100)) else (if i < 62 then (if i < 61 then 0x4400 else 0x5500) else (if i < 63 then 0x6600 else 0x0))))))

private def anchorWord (i : Nat) : Nat := (if i < 32 then (if i < 16 then (if i < 8 then (if i < 4 then (if i < 2 then (if i < 1 then 0x4 else 0x5) else (if i < 3 then 0x4 else 0x4)) else (if i < 6 then (if i < 5 then 0x4 else 0x2) else (if i < 7 then 0x5 else 0x5))) else (if i < 12 then (if i < 10 then (if i < 9 then 0x2 else 0x2) else (if i < 11 then 0x5 else 0x5)) else (if i < 14 then (if i < 13 then 0x8 else 0x5) else (if i < 15 then 0x4 else 0x4)))) else (if i < 24 then (if i < 20 then (if i < 18 then (if i < 17 then 0x5 else 0x4) else (if i < 19 then 0x2 else 0x2)) else (if i < 22 then (if i < 21 then 0x5 else 0x4) else (if i < 23 then 0x2 else 0x2))) else (if i < 28 then (if i < 26 then (if i < 25 then 0x5 else 0x2) else (if i < 27 then 0x4 else 0x4)) else (if i < 30 then (if i < 29 then 0x4 else 0x5) else (if i < 31 then 0x4 else 0x4))))) else (if i < 48 then (if i < 40 then (if i < 36 then (if i < 34 then (if i < 33 then 0x5 else 0x4) else (if i < 35 then 0x4 else 0x5)) else (if i < 38 then (if i < 37 then 0x8 else 0x1) else (if i < 39 then 0x1 else 0x1))) else (if i < 44 then (if i < 42 then (if i < 41 then 0x2 else 0x2) else (if i < 43 then 0x1 else 0x1)) else (if i < 46 then (if i < 45 then 0x1 else 0x1) else (if i < 47 then 0x1 else 0x1)))) else (if i < 56 then (if i < 52 then (if i < 50 then (if i < 49 then 0x2 else 0x2) else (if i < 51 then 0x1 else 0x1)) else (if i < 54 then (if i < 53 then 0x2 else 0x1) else (if i < 55 then 0x1 else 0x2))) else (if i < 60 then (if i < 58 then (if i < 57 then 0x1 else 0x1) else (if i < 59 then 0x1 else 0x8)) else (if i < 62 then (if i < 61 then 0x2 else 0x2) else (if i < 63 then 0x1 else 0x1))))))

def marks (c : Fin 64) : List Pair :=
  [pair (marksWord c %16),pair ((marksWord c >>> 4)%16),
   pair ((marksWord c >>> 8)%16),pair ((marksWord c >>>12)%16)]

def anchor (c : Fin 64) : Pair := pair (anchorWord c)

private def row (m : Fin 96) := fromCode (word m %256)

private def col (m : Fin 96) := fromCode ((word m >>>8)%256)

def act (m : Fin 96) (j : Pair) : Pair := (row m j.1,col m j.2)

end Xor84Global

namespace Xor84Global
open Sudoku81
def Normalized (c : Fin 64) (t : Finset Cell) : Prop :=
  (∀ j, (selected t true j).card=5+(marks c).count j) ∧
  (∀ b d : Q, ((anchor c).1,b,d,(anchor c).2)∈t ↔ canonical.testBit (pairIndex (b,d))=true)

def InOrbit (sizes : Pair → Nat) (c : Fin 64) : Prop :=
  ∃ a : Pair, ∃ m : Fin 96, ∀ j, sizes j = 5+(marks c).count (act m (xor4 j.1 a.1,xor4 j.2 a.2))

end Xor84Global

namespace Xor84Global
open Sudoku81
def oppositeSizes (s : Finset Cell) (j : Pair) := (selected s false (Prod.swap j)).card

/-- The first 60 weight classes need no opposite filter. Three surviving
    classes may use those three or class 56. Class 56 only needs itself. -/
def stage (c : Fin 64) : Nat := if c=56 then 2 else if c=12 ∨ c=13 ∨ c=40 then 1 else 0

end Xor84Global

namespace Xor84Global
open Sudoku81
def hardMask (i : Fin 8) : Nat := (if i.val < 4 then (if i.val < 2 then (if i.val < 1 then 0x1482 else 0x1824) else (if i.val < 3 then 0x2418 else 0x2841)) else (if i.val < 6 then (if i.val < 5 then 0x4128 else 0x4281) else (if i.val < 7 then 0x8142 else 0x8214)))

end Xor84Global

namespace Xor84Global.Blockers
open Sudoku81
def originalMasks : List Nat := [0x8412214868a15294164884292384481338a4583484438348c12916c2121c2c21,0x81622c18192442c11428a249418268153984483484638348c21511c2a21c1c22,0x8562241819a44281142ca241c1822815388448358443a348c21119c2221c1c62,0x83244a185842348114a62841412882953848843684934348c21151c22a1c1c22,0x822552884852258164909852234c8429114aa44181a44a124a190926942132c4,0x4a41214a18a4a41118a66c10416983482588182584525282c112829636081865,0x412a4a41a81414a11468a61481c369082815852854828252c381109616282865,0x84522588282552816298945243840c2918a44a41114aa4124903122ca4929164,0x88522548182552822549812692c0483414a44a81214aa411c22132944619294a,0x812552488852258229844c2352189064124aa48141a44a11c43221942629194a,0xc8162548682112c12384481386589424816152294c12218c3448849212854932,0x9442243888654381112cc6816182285442933844152882492c18811642c15922,0x982446384843258116c228851168c214413892442582384924851c12c2198162,0xc621124c885261812849851236844834845261281c21129c3184489342498522,0x982442384843258116c228851168c214413893442582384924851c12c2198162,0x9442243888254381112cc6816182285442933844153882492c18811642c15922,0x8413438432484838218c2c21c41212c112a4c8124169a5446941115a1a848423,0x83441483423838482c21812c14c2c21114caa61421854924611848529a1414a3,0x112c8641618228584982282544389241c26112c8181665842494591283498423,0x168228451168c2184429832494822851c11661c8282516842858941243944923]

end Xor84Global.Blockers

namespace Xor84Global.Blockers
open Sudoku81
/-- This is exactly the residual alternative in the public short-transversal statement. -/
def InResidualOrbit (s : Finset Cell) : Prop :=
  ∃ mask ∈ originalMasks, ∃ flip : Bool, ∃ f g h j u v : Q ≃ Q,
    (∀ a d, u (xor4 a d)=xor4 (f a) (j d)) ∧
    (∀ b c, v (xor4 b c)=xor4 (g b) (h c)) ∧
    ∀ p∈s, mask.testBit (Xor84Incidence.idx (if flip then (h p.2.2.1,j p.2.2.2,f p.1,g p.2.1)
                                          else (f p.1,g p.2.1,h p.2.2.1,j p.2.2.2)))=true

end Xor84Global.Blockers

namespace Xor84Hitting
open Sudoku81 Xor84Global Xor84Global.Blockers Xor84ShortPanel
def Counterexample (s : Finset Cell) : Prop := Hits s ∧ ¬InResidualOrbit s

end Xor84Hitting

namespace Xor84Hitting
open Sudoku81 Xor84Global Xor84Global.Blockers Xor84ShortPanel
abbrev WholeCases := ∀ c : Fin 64, stage c=0 → ∀ t : Finset Cell, t.card=84 → Normalized c t → ¬Counterexample t

abbrev MiddleCases := ∀ c : Fin 64, (c=12 ∨ c=13 ∨ c=40) → ∀ t : Finset Cell, t.card=84 → Normalized c t →
  (∃ o : Fin 64, 1≤stage o ∧ InOrbit (oppositeSizes t) o) → ¬Counterexample t

end Xor84Hitting

open Sudoku81 Xor84Global Xor84Global.Blockers Xor84ShortPanel Xor84Hitting
def code (i : Fin 71) : Fin 64 := ⟨(0xe1c3870e1c3870a068c7ef9ebc76e9cb76cd5a3364c582f5cb562b54a53a64a911a24280f9e3a70d9a3260b962a50992224078e16284880e182840608080 >>> (7*i.val))%64,Nat.mod_lt _ (by decide)⟩
def orientation (i : Fin 71) : Fin 8 := ⟨(i.val-63)%8,Nat.mod_lt _ (by decide)⟩
def normalized (i : Fin 71) : Prop :=
  if i.val<60 then ∀ s : Finset Cell, s.card=84 → Normalized (code i) s → ¬Counterexample s
  else if i.val<63 then ∀ s : Finset Cell, s.card=84 → Normalized (code i) s →
    (∃ o : Fin 64, 1≤stage o ∧ InOrbit (oppositeSizes s) o) → ¬Counterexample s
  else ∀ s : Finset Cell, s.card=84 → Normalized 56 s →
    (∀ j : Pair, (selected s false j).card=if (hardMask (orientation i)).testBit (pairIndex j) then 6 else 5) → ¬Counterexample s


end Xor84PublicCases
def sudoku16_xor_84_normalized_case (i : Fin 71) : Prop := Xor84PublicCases.normalized i
#print axioms sudoku16_xor_84_normalized_case


