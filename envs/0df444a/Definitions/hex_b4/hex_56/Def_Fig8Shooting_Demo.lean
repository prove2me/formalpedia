-- Prove2me | Definitions.hex_b4.hex_56.Def_Fig8Shooting_Demo
-- name    : Fig8Shooting_Demo
-- status  : Definition
-- author  : @xuanji
-- created : 2026-12-12T19:58:06.35577+00:00
-- url     : https://prove2.me/theorems/b456634f-2e54-55e2-a1b8-aa6926fbeed5
-- title:
--   Kernel checker comparing figure-eight boxes with the demo curve
-- statement:
--   Kernel-evaluable code (core Lean only) extending `Fig8Shooting_Checker`: interval enclosures `CS` of $(\cos a, \sin a)$, rotation by a fixed angle enclosure, the base angle $\pi/4800$ (`baseA`), a Chebyshev recurrence for $\sin(m a)$, interval versions `DXI`, `DYI` of the demo Fourier series with rational coefficient enclosures, and the check `chkPt` that the squared distance from a position box to the demo curve, inflated by a Lipschitz slack for an angle error of $\pi/4800$, is below $10^{-4}$. `runD` runs the integrator `step` while advancing three angle cursors (for body 0, the mirrored body 1, and the mirrored, negated body 2) and checking `chkD` on every a-priori box. The data `DA1..DA10`, `DB1..DB10`, `DC1..DC10` are the cursor enclosures after each block of 40 steps. These definitions carry no mathematical claims.
-- source:
--   Own computer-assisted proof; comparison against the curve of the demo https://dangries.com/rectangleworld/demos/nBody/

import Definitions.hex_7e.hex_89.Def_Fig8Shooting_Data

/-! Kernel-evaluable comparison of figure-eight shooting boxes with the demo Fourier curve `Figure8.demoCurve`, and the cursor data for it. -/


/-! Kernel-evaluable comparison of the shooting boxes with the demo Fourier curve. -/

namespace Fig8C

structure CS where
  c : IV
  s : IV
deriving Repr, DecidableEq

def CS.rot (a b : CS) : CS := ⟨(a.c.mul b.c).sub (a.s.mul b.s), (a.s.mul b.c).add (a.c.mul b.s)⟩
def CS.cj (a : CS) : CS := ⟨a.c, a.s.neg⟩

/-- enclosure of `(cos (π/4800), sin (π/4800))` -/
def baseA : CS := ⟨⟨1208925560681800731519540, 1208925560682042516683464⟩,
  ⟨791240042062990217476, 791240042304775381400⟩⟩
def oneCS : CS := ⟨⟨S, S⟩, ⟨0, 0⟩⟩
def rotN (b : CS) : Nat → CS → CS
  | 0, x => x
  | n + 1, x => rotN b n (x.rot b)
def base2 : CS := baseA.rot baseA

/-- `(sin (m a), sin ((m+1) a))` from `(cos a, sin a)` by the Chebyshev recurrence -/
def chebP (x : CS) : Nat → IV × IV
  | 0 => (⟨0, 0⟩, x.s)
  | m + 1 => ((chebP x m).2, ((x.c.mul (chebP x m).2).add (x.c.mul (chebP x m).2)).sub (chebP x m).1)
def sinN (x : CS) (m : Nat) : IV := (chebP x m).1

def cX1 : IV := ⟨1324835095708613546943512, 1324835095708613546943513⟩
def cX5 : IV := ⟨-30558416355992093846239, -30558416355992093846238⟩
def cX7 : IV := ⟨-7071542617453467621308, -7071542617453467621307⟩
def cX11 : IV := ⟨508956457164318781064, 508956457164318781065⟩
def cX13 : IV := ⟨147779899268569445042, 147779899268569445043⟩
def cY2 : IV := ⟨407750141482405643385047, 407750141482405643385048⟩
def cY4 : IV := ⟨67351542570672259679532, 67351542570672259679533⟩
def cY8 : IV := ⟨-3615850064194124083648, -3615850064194124083647⟩
def cY10 : IV := ⟨-970072068932296613428, -970072068932296613427⟩
def cY14 : IV := ⟨81910234139652893201, 81910234139652893202⟩
def cY16 : IV := ⟨25026006020750309944, 25026006020750309945⟩

def DXI (x : CS) : IV :=
  ((((cX1.mul (sinN x 1)).add (cX5.mul (sinN x 5))).add (cX7.mul (sinN x 7))).add
    (cX11.mul (sinN x 11))).add (cX13.mul (sinN x 13))
def DYI (x : CS) : IV :=
  (((((cY2.mul (sinN x 2)).add (cY4.mul (sinN x 4))).add (cY8.mul (sinN x 8))).add
    (cY10.mul (sinN x 10))).add (cY14.mul (sinN x 14))).add (cY16.mul (sinN x 16))

/-- Lipschitz slacks `L · π/4800` -/
def slX : Int := 1004425136894438118143
def slY : Int := 736367216213706346480
/-- `10⁻⁴` (scaled, rounded down) -/
def bnd : Int := 120892581961462917470

def dist2 (P : P2) (x : CS) : IV :=
  ((P.x.sub (DXI x)).infl slX).sq.add ((P.y.sub (DYI x)).infl slY).sq
def chkPt (P : P2) (x : CS) : Bool := decide ((dist2 P x).hi < bnd)

def chkD (Bx : St) (A B C : CS) : Bool :=
  chkPt Bx.q0 A && chkPt ⟨Bx.q1.x, Bx.q1.y.neg⟩ B && chkPt ⟨Bx.q2.x.neg, Bx.q2.y⟩ C

def runD (d : HD) : Nat → St → CS → CS → CS → Option (St × CS × CS × CS)
  | 0, x, A, B, C => some (x, A, B, C)
  | k + 1, x, A, B, C => match step d (fun _ => true) x with
    | none => none
    | some (Bx, y) => if chkD Bx A B C then runD d k y (A.rot base2) (B.rot base2.cj) (C.rot base2) else none

def A0 : CS := rotN baseA 1 oneCS
def B0 : CS := rotN baseA 1599 oneCS
def C0 : CS := rotN baseA 1601 oneCS

end Fig8C


namespace Fig8C

def DA1 : CS :=
  { c := { lo := 1207227359902165097082748, hi := 1207227359922783615755830 }, s := { lo := 64060430909721410251822, hi := 64060430930339928924902 } }
def DB1 : CS :=
  { c := { lo := 659091640040259503708053, hi := 659091640980464250987526 }, s := { lo := 1013459345897704737409124, hi := 1013459346837909484688582 } }
def DC1 : CS :=
  { c := { lo := 548135718931253037375362, hi := 548135719872971920716283 }, s := { lo := 1077519776816978338972530, hi := 1077519777758697222313436 } }

def DA2 : CS :=
  { c := { lo := 1202220232841315396400746, hi := 1202220232884388446779136 }, s := { lo := 127154036587975084716270, hi := 127154036631048135094656 } }
def DB2 : CS :=
  { c := { lo := 711228741819856712544009, hi := 711228742838142381073776 }, s := { lo := 977576243788974552537722, hi := 977576244807260221067480 } }
def DC2 : CS :=
  { c := { lo := 490991490024480381475651, hi := 490991491043224368049827 }, s := { lo := 1104730280398257003433171, hi := 1104730281417000990007337 } }

def DA3 : CS :=
  { c := { lo := 1193917903686426995979088, hi := 1193917903754085405669426 }, s := { lo := 189899121889185391445169, hi := 189899121956843801135501 } }
def DB3 : CS :=
  { c := { lo := 761416415051422917110453, hi := 761416416152211405643407 }, s := { lo := 939013673142903877963657, hi := 939013674243692366496595 } }
def DC3 : CS :=
  { c := { lo := 432501487568750292152915, hi := 432501488668127786720422 }, s := { lo := 1128912795066623971256169, hi := 1128912796166001465823663 } }

def DA4 : CS :=
  { c := { lo := 1182343128544565257817412, hi := 1182343128638993194125016 }, s := { lo := 252123706895838754393624, hi := 252123706990266690701211 } }
def DB4 : CS :=
  { c := { lo := 809517098810939182770544, hi := 809517099998813466424277 }, s := { lo := 897877331284988567412282, hi := 897877332472862851066005 } }
def DC4 : CS :=
  { c := { lo := 372826028595031899275445, hi := 372826029778773903466697 }, s := { lo := 1150001038230107429718530, hi := 1150001039413849433909765 } }

def DA5 : CS :=
  { c := { lo := 1167527633069777665766104, hi := 1167527633193213129971253 }, s := { lo := 313657238345546205759091, hi := 313657238468981669964220 } }
def DB5 : CS :=
  { c := { lo := 855398952467454210939831, hi := 855398953747166566120011 }, s := { lo := 854279970068705104053833, hi := 854279971348417459234006 } }
def DC5 : CS :=
  { c := { lo := 312128679388200843492845, hi := 312128680660169175195603 }, s := { lo := 1167937208479841053690801, hi := 1167937209751809385393549 } }

def DA6 : CS :=
  { c := { lo := 1149512025505281130590680, hi := 1149512025660016652583645 }, s := { lo := 374331057105680408270955, hi := 374331057260415930263906 } }
def DB6 : CS :=
  { c := { lo := 898936217049089088760563, hi := 898936218425569969919617 }, s := { lo := 808341086830516948765946, hi := 808341088206997829924985 } }
def DC6 : CS :=
  { c := { lo := 250575807163221290056310, hi := 250575808527417434465668 }, s := { lo := 1182672144019707486454751, hi := 1182672145383903630864103 } }

def DA7 : CS :=
  { c := { lo := 1128345685379089793501476, hi := 1128345685567473343549291 }, s := { lo := 433978860456334650857794, hi := 433978860644718200905594 } }
def DB7 : CS :=
  { c := { lo := 940009559939637222354052, hi := 940009561418004826157985 }, s := { lo := 760186596855980863912180, hi := 760186598334348467716097 } }
def DC7 : CS :=
  { c := { lo := 188336124064173233677471, hi := 188336125524747854906503 }, s := { lo := 1194165457415403781138721, hi := 1194165458875978402367746 } }

def DA8 : CS :=
  { c := { lo := 1104086628158160875165765, hi := 1104086628382597009991283 }, s := { lo := 492437157914518359478321, hi := 492437158138954494303825 } }
def DB8 : CS :=
  { c := { lo := 978506401960970031192941, hi := 978506403546540585000804 }, s := { lo := 709948488254700846993338, hi := 709948489840271400801187 } }
def DC8 : CS :=
  { c := { lo := 125580224735992062917328, hi := 125580226297255206109110 }, s := { lo := 1202385646293590979261684, hi := 1202385647854854122453470 } }

def DA9 : CS :=
  { c := { lo := 1076801346232032148127034, hi := 1076801346494983408894980 }, s := { lo := 549545719350206686644072, hi := 549545719613157947412003 } }
def DB9 : CS :=
  { c := { lo := 1014321225944738263110344, hi := 1014321227643037076073918 }, s := { lo := 657764460190093434397411, hi := 657764461888392247360975 } }
def DC9 : CS :=
  { c := { lo := 62480118736404101461550, hi := 62480120402836116457694 }, s := { lo := 1207310179687709150491242, hi := 1207310181354141165487388 } }

def DA10 : CS :=
  { c := { lo := 1046564626661803828671010, hi := 1046564626965792408898489 }, s := { lo := 605148014165989235316965, hi := 605148014469977815544435 } }
def DB10 : CS :=
  { c := { lo := 1047355865947595343412093, hi := 1047355867764368659983369 }, s := { lo := 603777545455551440424740, hi := 603777547272324756996015 } }
def DC10 : CS :=
  { c := { lo := -791240930315492268384, hi := -791239154052273457279 }, s := { lo := 1208925559793790014831481, hi := 1208925561570053233642578 } }

def DAS : Nat → CS
  | 0 => A0 | 1 => DA1 | 2 => DA2 | 3 => DA3 | 4 => DA4 | 5 => DA5 | 6 => DA6 | 7 => DA7 | 8 => DA8 | 9 => DA9 | _ => DA10
def DBS : Nat → CS
  | 0 => B0 | 1 => DB1 | 2 => DB2 | 3 => DB3 | 4 => DB4 | 5 => DB5 | 6 => DB6 | 7 => DB7 | 8 => DB8 | 9 => DB9 | _ => DB10
def DCS : Nat → CS
  | 0 => C0 | 1 => DC1 | 2 => DC2 | 3 => DC3 | 4 => DC4 | 5 => DC5 | 6 => DC6 | 7 => DC7 | 8 => DC8 | 9 => DC9 | _ => DC10

end Fig8C


