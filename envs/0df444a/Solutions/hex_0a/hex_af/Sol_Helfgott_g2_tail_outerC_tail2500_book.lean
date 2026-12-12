-- Prove2me | solution 1 for Helfgott.g2_tail_outerC_tail2500_book
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-12T16:36:50.257818+00:00
-- url     : https://prove2.me/submissions/46e19b8f-7474-4c2f-b391-0b89a0127e0f

import Mathlib
import Definitions.hex_7e.hex_ab.Def_V2T22a_G2TailNumCore
import Theorems.hex_df.hex_89.Thm_Helfgott_g2_tail_tv_table_book

set_option maxHeartbeats 8000000
set_option maxRecDepth 30000

open Finset
open TernaryGoldbach.MinorArcs.T2K
open TernaryGoldbach.MinorArcs.G2TailNum

abbrev keysLit : List ℕ := [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 111, 112, 113, 114, 116, 117, 119, 120, 121, 123, 125, 126, 128, 129, 131, 133, 135, 136, 138, 140, 142, 144, 147, 149, 151, 153, 156, 158, 161, 163, 166, 169, 172, 175, 178, 181, 185, 188, 192, 196, 200, 204, 208, 212, 217, 222, 227, 232, 238, 243, 250, 256, 263, 270, 277, 285, 294, 303, 312, 322, 333, 344, 357, 370, 384, 400, 416, 434, 454, 476, 500, 526, 555, 588, 625, 666, 714, 769, 833, 909, 1000, 1111, 1250, 1428, 1666, 2000, 2500, 3333, 5000, 10000]

abbrev valsLit : List (ℕ × ℕ) := [(549755813888, 1482550931899), (274877906944, 443447499267), (137438953472, 149358263620), (68719476736, 182429718048), (68719476736, 92230661317), (68719476736, 89282741497), (34359738368, 98807700770), (34359738368, 98455204171), (34359738368, 98144280135), (34359738368, 97866149107), (34359738368, 75159238358), (34359738368, 75158763785), (34359738368, 75158327221), (34359738368, 62251995107), (34359738368, 62181447269), (34359738368, 55251847296), (34359738368, 48742488694), (34359738368, 48736383500), (34359738368, 48730608481), (34359738368, 44890901166), (34359738368, 41238572874), (34359738368, 41225588640), (34359738368, 38904430074), (34359738368, 38902874884), (34359738368, 38901383189), (34359738368, 38899950007), (34359738368, 37368410353), (34359738368, 35892575560), (34359738368, 34468535265), (34359738368, 34460474532), (17179869184, 67148357781), (17179869184, 59875584790), (17179869184, 52826625307), (17179869184, 50999096419), (17179869184, 50983724528), (17179869184, 49913025600), (17179869184, 48871664612), (17179869184, 48868292265), (17179869184, 47935227486), (17179869184, 44179496612), (17179869184, 40516509377), (17179869184, 39561541153), (17179869184, 39554401697), (17179869184, 38965803609), (17179869184, 38390433571), (17179869184, 37827710058), (17179869184, 37826974723), (17179869184, 37311460035), (17179869184, 36806575277), (17179869184, 36311890912), (17179869184, 35827002925), (17179869184, 35826082659), (17179869184, 35825179924), (17179869184, 35399911306), (17179869184, 34982446224), (17179869184, 34979799943), (17179869184, 34977200500), (17179869184, 34719485233), (17179869184, 33622937647), (17179869184, 33364679072), (17179869184, 33110689429), (17179869184, 33110669312), (17179869184, 32872744762), (17179869184, 32638567211), (17179869184, 32408020467), (17179869184, 31533606574), (17179869184, 31303423917), (17179869184, 31301986716), (17179869184, 31300570497), (17179869184, 31091918843), (17179869184, 31090066045), (17179869184, 30961095392), (17179869184, 30833903701), (17179869184, 30286737009), (17179869184, 30159292274), (17179869184, 30033535598), (17179869184, 29909422848), (17179869184, 29909388000), (17179869184, 29791570490), (17179869184, 29324265623), (17179869184, 28862765937), (17179869184, 28406928966), (17179869184, 28286435275), (17179869184, 27846676976), (17179869184, 27412123040), (17179869184, 27290758313), (17179869184, 27288758719), (17179869184, 27225253954), (17179869184, 27162466772), (17179869184, 27161069974), (17179869184, 27159688610), (17179869184, 27101991049), (17179869184, 27044917257), (17179869184, 26788972800), (17179869184, 26200296254), (17179869184, 25153560034), (17179869184, 24117671015), (17179869184, 23539068437), (17179869184, 22966340097), (17179869184, 22399367919), (17179869184, 21838037348), (17179869184, 21579549676), (17179869184, 21505402361), (17179869184, 21503742656), (17179869184, 21502098834), (17179869184, 21468480226), (17179869184, 21467031580), (17179869184, 21434779549), (17179869184, 21402824775), (17179869184, 20895512267), (17179869184, 20745102850), (17179869184, 20596030423), (17179869184, 20254036638), (17179869184, 19307539660), (17179869184, 18972381446), (17179869184, 18490926337), (17179869184, 18451279584), (17179869184, 18411961853), (17179869184, 18372644204), (17179869184, 18322545024), (17179869184, 18297795237), (17179869184, 18273093254), (17179869184, 18272946555), (17179869184, 18249640455), (17179869184, 18191159102), (17179869184, 18170750868), (17179869184, 18150661901), (17179869184, 18130630208), (17179869184, 18013011457), (17179869184, 17895930113), (17179869184, 17879966284), (17179869184, 17636978758), (17179869184, 17323222113), (17179869184, 17186750229), (8589934592, 34306005504), (8589934592, 34239999995), (8589934592, 34207597707), (8589934592, 33935928066), (8589934592, 33414006935), (8589934592, 33143863337), (8589934592, 32961864553), (8589934592, 32927795065), (8589934592, 32838124082), (8589934592, 32676395930), (8589934592, 32645823361), (8589934592, 32280222293), (8589934592, 32182095110), (8589934592, 31940452857), (8589934592, 31138711849), (8589934592, 29554318170), (8589934592, 28225948750), (8589934592, 27969827647), (8589934592, 27940109396), (8589934592, 27726019030), (8589934592, 26071689285), (8589934592, 24599888251), (8589934592, 23821632454), (8589934592, 23598529675), (8589934592, 23537983196), (8589934592, 23521732204), (8589934592, 23460025969), (8589934592, 23436392073), (8589934592, 23410029472), (8589934592, 23371899395), (8589934592, 23129254774), (8589934592, 21904301515), (8589934592, 21201347722), (8589934592, 21187204924), (8589934592, 21053336258), (8589934592, 20961540500), (8589934592, 20496067591), (8589934592, 20100520598), (8589934592, 20009251415), (8589934592, 19992251548), (8589934592, 19828387841), (8589934592, 19717668704), (8589934592, 19581125632), (8589934592, 19013146722), (8589934592, 18634250968), (8589934592, 18389610272), (8589934592, 18256592145), (8589934592, 17989219882), (8589934592, 16931254021), (8589934592, 16378222721), (8589934592, 16018673476), (8589934592, 15208387727), (8589934592, 15180068899), (8589934592, 15103611381), (8589934592, 15052367220), (8589934592, 14773441454), (8589934592, 14468008787), (8589934592, 14128658837), (8589934592, 13737302724), (8589934592, 13443943651), (8589934592, 13191502752), (8589934592, 12944398751), (8589934592, 12324736535), (8589934592, 11991596548), (8589934592, 11708291210)]

/-- The certificate already established on the node `Helfgott.g2_tail_tv_table_book`. -/
theorem hTab : keysLit.map (fun k => sV.tv.get (1, 0) k) = valsLit :=
  Helfgott.g2_tail_tv_table_book

namespace OuterCGadget

def gT (k : ℕ) : ℕ × ℕ :=
  (if k ≤ 99 then
  (if k ≤ 49 then
    (if k ≤ 24 then
      (if k ≤ 12 then
        (if k ≤ 6 then
          (if k ≤ 3 then
            (if k ≤ 1 then
              (549755813888, 1482550931899)
              else
              (if k ≤ 2 then
                (274877906944, 443447499267)
                else
                (137438953472, 149358263620)))
            else
            (if k ≤ 4 then
              (68719476736, 182429718048)
              else
              (if k ≤ 5 then
                (68719476736, 92230661317)
                else
                (68719476736, 89282741497))))
          else
          (if k ≤ 9 then
            (if k ≤ 7 then
              (34359738368, 98807700770)
              else
              (if k ≤ 8 then
                (34359738368, 98455204171)
                else
                (34359738368, 98144280135)))
            else
            (if k ≤ 10 then
              (34359738368, 97866149107)
              else
              (if k ≤ 11 then
                (34359738368, 75159238358)
                else
                (34359738368, 75158763785)))))
        else
        (if k ≤ 18 then
          (if k ≤ 15 then
            (if k ≤ 13 then
              (34359738368, 75158327221)
              else
              (if k ≤ 14 then
                (34359738368, 62251995107)
                else
                (34359738368, 62181447269)))
            else
            (if k ≤ 16 then
              (34359738368, 55251847296)
              else
              (if k ≤ 17 then
                (34359738368, 48742488694)
                else
                (34359738368, 48736383500))))
          else
          (if k ≤ 21 then
            (if k ≤ 19 then
              (34359738368, 48730608481)
              else
              (if k ≤ 20 then
                (34359738368, 44890901166)
                else
                (34359738368, 41238572874)))
            else
            (if k ≤ 22 then
              (34359738368, 41225588640)
              else
              (if k ≤ 23 then
                (34359738368, 38904430074)
                else
                (34359738368, 38902874884))))))
      else
      (if k ≤ 36 then
        (if k ≤ 30 then
          (if k ≤ 27 then
            (if k ≤ 25 then
              (34359738368, 38901383189)
              else
              (if k ≤ 26 then
                (34359738368, 38899950007)
                else
                (34359738368, 37368410353)))
            else
            (if k ≤ 28 then
              (34359738368, 35892575560)
              else
              (if k ≤ 29 then
                (34359738368, 34468535265)
                else
                (34359738368, 34460474532))))
          else
          (if k ≤ 33 then
            (if k ≤ 31 then
              (17179869184, 67148357781)
              else
              (if k ≤ 32 then
                (17179869184, 59875584790)
                else
                (17179869184, 52826625307)))
            else
            (if k ≤ 34 then
              (17179869184, 50999096419)
              else
              (if k ≤ 35 then
                (17179869184, 50983724528)
                else
                (17179869184, 49913025600)))))
        else
        (if k ≤ 42 then
          (if k ≤ 39 then
            (if k ≤ 37 then
              (17179869184, 48871664612)
              else
              (if k ≤ 38 then
                (17179869184, 48868292265)
                else
                (17179869184, 47935227486)))
            else
            (if k ≤ 40 then
              (17179869184, 44179496612)
              else
              (if k ≤ 41 then
                (17179869184, 40516509377)
                else
                (17179869184, 39561541153))))
          else
          (if k ≤ 45 then
            (if k ≤ 43 then
              (17179869184, 39554401697)
              else
              (if k ≤ 44 then
                (17179869184, 38965803609)
                else
                (17179869184, 38390433571)))
            else
            (if k ≤ 47 then
              (if k ≤ 46 then
                (17179869184, 37827710058)
                else
                (17179869184, 37826974723))
              else
              (if k ≤ 48 then
                (17179869184, 37311460035)
                else
                (17179869184, 36806575277)))))))
    else
    (if k ≤ 74 then
      (if k ≤ 61 then
        (if k ≤ 55 then
          (if k ≤ 52 then
            (if k ≤ 50 then
              (17179869184, 36311890912)
              else
              (if k ≤ 51 then
                (17179869184, 35827002925)
                else
                (17179869184, 35826082659)))
            else
            (if k ≤ 53 then
              (17179869184, 35825179924)
              else
              (if k ≤ 54 then
                (17179869184, 35399911306)
                else
                (17179869184, 34982446224))))
          else
          (if k ≤ 58 then
            (if k ≤ 56 then
              (17179869184, 34979799943)
              else
              (if k ≤ 57 then
                (17179869184, 34977200500)
                else
                (17179869184, 34719485233)))
            else
            (if k ≤ 59 then
              (17179869184, 33622937647)
              else
              (if k ≤ 60 then
                (17179869184, 33364679072)
                else
                (17179869184, 33110689429)))))
        else
        (if k ≤ 67 then
          (if k ≤ 64 then
            (if k ≤ 62 then
              (17179869184, 33110669312)
              else
              (if k ≤ 63 then
                (17179869184, 32872744762)
                else
                (17179869184, 32638567211)))
            else
            (if k ≤ 65 then
              (17179869184, 32408020467)
              else
              (if k ≤ 66 then
                (17179869184, 31533606574)
                else
                (17179869184, 31303423917))))
          else
          (if k ≤ 70 then
            (if k ≤ 68 then
              (17179869184, 31301986716)
              else
              (if k ≤ 69 then
                (17179869184, 31300570497)
                else
                (17179869184, 31091918843)))
            else
            (if k ≤ 72 then
              (if k ≤ 71 then
                (17179869184, 31090066045)
                else
                (17179869184, 30961095392))
              else
              (if k ≤ 73 then
                (17179869184, 30833903701)
                else
                (17179869184, 30286737009))))))
      else
      (if k ≤ 86 then
        (if k ≤ 80 then
          (if k ≤ 77 then
            (if k ≤ 75 then
              (17179869184, 30159292274)
              else
              (if k ≤ 76 then
                (17179869184, 30033535598)
                else
                (17179869184, 29909422848)))
            else
            (if k ≤ 78 then
              (17179869184, 29909388000)
              else
              (if k ≤ 79 then
                (17179869184, 29791570490)
                else
                (17179869184, 29324265623))))
          else
          (if k ≤ 83 then
            (if k ≤ 81 then
              (17179869184, 28862765937)
              else
              (if k ≤ 82 then
                (17179869184, 28406928966)
                else
                (17179869184, 28286435275)))
            else
            (if k ≤ 84 then
              (17179869184, 27846676976)
              else
              (if k ≤ 85 then
                (17179869184, 27412123040)
                else
                (17179869184, 27290758313)))))
        else
        (if k ≤ 92 then
          (if k ≤ 89 then
            (if k ≤ 87 then
              (17179869184, 27288758719)
              else
              (if k ≤ 88 then
                (17179869184, 27225253954)
                else
                (17179869184, 27162466772)))
            else
            (if k ≤ 90 then
              (17179869184, 27161069974)
              else
              (if k ≤ 91 then
                (17179869184, 27159688610)
                else
                (17179869184, 27101991049))))
          else
          (if k ≤ 95 then
            (if k ≤ 93 then
              (17179869184, 27044917257)
              else
              (if k ≤ 94 then
                (17179869184, 26788972800)
                else
                (17179869184, 26200296254)))
            else
            (if k ≤ 97 then
              (if k ≤ 96 then
                (17179869184, 25153560034)
                else
                (17179869184, 24117671015))
              else
              (if k ≤ 98 then
                (17179869184, 23539068437)
                else
                (17179869184, 22966340097))))))))
  else
  (if k ≤ 196 then
    (if k ≤ 131 then
      (if k ≤ 112 then
        (if k ≤ 105 then
          (if k ≤ 102 then
            (if k ≤ 100 then
              (17179869184, 22399367919)
              else
              (if k ≤ 101 then
                (17179869184, 21838037348)
                else
                (17179869184, 21579549676)))
            else
            (if k ≤ 103 then
              (17179869184, 21505402361)
              else
              (if k ≤ 104 then
                (17179869184, 21503742656)
                else
                (17179869184, 21502098834))))
          else
          (if k ≤ 108 then
            (if k ≤ 106 then
              (17179869184, 21468480226)
              else
              (if k ≤ 107 then
                (17179869184, 21467031580)
                else
                (17179869184, 21434779549)))
            else
            (if k ≤ 109 then
              (17179869184, 21402824775)
              else
              (if k ≤ 111 then
                (17179869184, 20895512267)
                else
                (17179869184, 20745102850)))))
        else
        (if k ≤ 120 then
          (if k ≤ 116 then
            (if k ≤ 113 then
              (17179869184, 20596030423)
              else
              (if k ≤ 114 then
                (17179869184, 20254036638)
                else
                (17179869184, 19307539660)))
            else
            (if k ≤ 117 then
              (17179869184, 18972381446)
              else
              (if k ≤ 119 then
                (17179869184, 18490926337)
                else
                (17179869184, 18451279584))))
          else
          (if k ≤ 125 then
            (if k ≤ 121 then
              (17179869184, 18411961853)
              else
              (if k ≤ 123 then
                (17179869184, 18372644204)
                else
                (17179869184, 18322545024)))
            else
            (if k ≤ 128 then
              (if k ≤ 126 then
                (17179869184, 18297795237)
                else
                (17179869184, 18273093254))
              else
              (if k ≤ 129 then
                (17179869184, 18272946555)
                else
                (17179869184, 18249640455))))))
      else
      (if k ≤ 156 then
        (if k ≤ 142 then
          (if k ≤ 136 then
            (if k ≤ 133 then
              (17179869184, 18191159102)
              else
              (if k ≤ 135 then
                (17179869184, 18170750868)
                else
                (17179869184, 18150661901)))
            else
            (if k ≤ 138 then
              (17179869184, 18130630208)
              else
              (if k ≤ 140 then
                (17179869184, 18013011457)
                else
                (17179869184, 17895930113))))
          else
          (if k ≤ 149 then
            (if k ≤ 144 then
              (17179869184, 17879966284)
              else
              (if k ≤ 147 then
                (17179869184, 17636978758)
                else
                (17179869184, 17323222113)))
            else
            (if k ≤ 151 then
              (17179869184, 17186750229)
              else
              (if k ≤ 153 then
                (8589934592, 34306005504)
                else
                (8589934592, 34239999995)))))
        else
        (if k ≤ 172 then
          (if k ≤ 163 then
            (if k ≤ 158 then
              (8589934592, 34207597707)
              else
              (if k ≤ 161 then
                (8589934592, 33935928066)
                else
                (8589934592, 33414006935)))
            else
            (if k ≤ 166 then
              (8589934592, 33143863337)
              else
              (if k ≤ 169 then
                (8589934592, 32961864553)
                else
                (8589934592, 32927795065))))
          else
          (if k ≤ 181 then
            (if k ≤ 175 then
              (8589934592, 32838124082)
              else
              (if k ≤ 178 then
                (8589934592, 32676395930)
                else
                (8589934592, 32645823361)))
            else
            (if k ≤ 188 then
              (if k ≤ 185 then
                (8589934592, 32280222293)
                else
                (8589934592, 32182095110))
              else
              (if k ≤ 192 then
                (8589934592, 31940452857)
                else
                (8589934592, 31138711849)))))))
    else
    (if k ≤ 384 then
      (if k ≤ 256 then
        (if k ≤ 222 then
          (if k ≤ 208 then
            (if k ≤ 200 then
              (8589934592, 29554318170)
              else
              (if k ≤ 204 then
                (8589934592, 28225948750)
                else
                (8589934592, 27969827647)))
            else
            (if k ≤ 212 then
              (8589934592, 27940109396)
              else
              (if k ≤ 217 then
                (8589934592, 27726019030)
                else
                (8589934592, 26071689285))))
          else
          (if k ≤ 238 then
            (if k ≤ 227 then
              (8589934592, 24599888251)
              else
              (if k ≤ 232 then
                (8589934592, 23821632454)
                else
                (8589934592, 23598529675)))
            else
            (if k ≤ 243 then
              (8589934592, 23537983196)
              else
              (if k ≤ 250 then
                (8589934592, 23521732204)
                else
                (8589934592, 23460025969)))))
        else
        (if k ≤ 303 then
          (if k ≤ 277 then
            (if k ≤ 263 then
              (8589934592, 23436392073)
              else
              (if k ≤ 270 then
                (8589934592, 23410029472)
                else
                (8589934592, 23371899395)))
            else
            (if k ≤ 285 then
              (8589934592, 23129254774)
              else
              (if k ≤ 294 then
                (8589934592, 21904301515)
                else
                (8589934592, 21201347722))))
          else
          (if k ≤ 333 then
            (if k ≤ 312 then
              (8589934592, 21187204924)
              else
              (if k ≤ 322 then
                (8589934592, 21053336258)
                else
                (8589934592, 20961540500)))
            else
            (if k ≤ 357 then
              (if k ≤ 344 then
                (8589934592, 20496067591)
                else
                (8589934592, 20100520598))
              else
              (if k ≤ 370 then
                (8589934592, 20009251415)
                else
                (8589934592, 19992251548))))))
      else
      (if k ≤ 714 then
        (if k ≤ 500 then
          (if k ≤ 434 then
            (if k ≤ 400 then
              (8589934592, 19828387841)
              else
              (if k ≤ 416 then
                (8589934592, 19717668704)
                else
                (8589934592, 19581125632)))
            else
            (if k ≤ 454 then
              (8589934592, 19013146722)
              else
              (if k ≤ 476 then
                (8589934592, 18634250968)
                else
                (8589934592, 18389610272))))
          else
          (if k ≤ 588 then
            (if k ≤ 526 then
              (8589934592, 18256592145)
              else
              (if k ≤ 555 then
                (8589934592, 17989219882)
                else
                (8589934592, 16931254021)))
            else
            (if k ≤ 625 then
              (8589934592, 16378222721)
              else
              (if k ≤ 666 then
                (8589934592, 16018673476)
                else
                (8589934592, 15208387727)))))
        else
        (if k ≤ 1250 then
          (if k ≤ 909 then
            (if k ≤ 769 then
              (8589934592, 15180068899)
              else
              (if k ≤ 833 then
                (8589934592, 15103611381)
                else
                (8589934592, 15052367220)))
            else
            (if k ≤ 1000 then
              (8589934592, 14773441454)
              else
              (if k ≤ 1111 then
                (8589934592, 14468008787)
                else
                (8589934592, 14128658837))))
          else
          (if k ≤ 2000 then
            (if k ≤ 1428 then
              (8589934592, 13737302724)
              else
              (if k ≤ 1666 then
                (8589934592, 13443943651)
                else
                (8589934592, 13191502752)))
            else
            (if k ≤ 3333 then
              (if k ≤ 2500 then
                (8589934592, 12944398751)
                else
                (8589934592, 12324736535))
              else
              (if k ≤ 5000 then
                (8589934592, 11991596548)
                else
                (8589934592, 11708291210)))))))))


/-- `innerC` with the trie replaced by a function and the `den₁` list by `den₁` itself; `m = d * a`
tracks the current grid block, so every lookup is of the shape `⌊X/n⌋`. -/
def innerG (g : ℕ → ℕ × ℕ) (d : ℕ) (ps : List ℕ) :
    ℕ → ℕ → ℕ → ℕ × ℕ × ℕ × ℕ × ℕ → ℕ × ℕ × ℕ
  | 0, _, _, (s1, sl, sv, bh, k) =>
    let v := g k
    (s1, sl + bh * v.1, sv + bh * v.2)
  | f + 1, a, m, (s1, sl, sv, bh, k) =>
    let sg := sgc ps a
    let lo := SH * sg / den1 a
    let hi := cdiv (SH * sg) (den1 a)
    let k' := XX / m
    if k' = k then innerG g d ps f (a + 1) (m + d) (s1 + lo, sl, sv, bh + hi, k)
    else
      let v := g k
      innerG g d ps f (a + 1) (m + d) (s1 + lo, sl + bh * v.1, sv + bh * v.2, hi, k')

def termG (g : ℕ → ℕ × ℕ) (d : ℕ) : ℕ :=
  let ps := oddPrimes d
  if ps.prod = d then
    let sg := (ps.map (· + 1)).prod
    let r := innerG g d ps (XX / d) 1 d (0, 0, 0, 0, XX / d)
    let B := cdiv (2 * P1n * sg * SH) (P1d * d)
    let tH := B - r.1
    let v1 := g 1
    let Lam := r.2.1 + v1.1 * tH
    let Xi := r.2.2 + v1.2 * tH
    cdiv (Lam * Xi) (sg * sg)
  else 0

def outerG (g : ℕ → ℕ × ℕ) : ℕ → ℕ
  | 0 => 0
  | i + 1 => outerG g i + termG g (2 * i + 1)

theorem innerC_eq {tv : Tr (ℕ × ℕ)} {g : ℕ → ℕ × ℕ}
    (hg : ∀ n, 1 ≤ n → n ≤ XX → tv.get (1, 0) (XX / n) = g (XX / n))
    (d : ℕ) (ps : List ℕ) (hd : 1 ≤ d) (hdX : d ≤ XX) :
    ∀ (f a m : ℕ) (L : List ℕ) (st : ℕ × ℕ × ℕ × ℕ × ℕ), 1 ≤ a → m = d * a →
      (∀ i, i < f → d * (a + i) ≤ XX) →
      (∀ i, i < f → L[i]? = some (den1 (a + i))) →
      (∃ j, 1 ≤ j ∧ j ≤ XX ∧ st.2.2.2.2 = XX / j) →
      innerC tv d ps f a L st = innerG g d ps f a m st := by
  intro f
  induction f with
  | zero =>
      intro a m L st ha _ _ _ hkv
      obtain ⟨s1, sl, sv, bh, k⟩ := st
      obtain ⟨j, hj1, hj2, rfl⟩ := hkv
      show (s1, sl + bh * (tv.get (1, 0) (XX / j)).1, sv + bh * (tv.get (1, 0) (XX / j)).2) = _
      rw [hg j hj1 hj2]
      rfl
  | succ f ih =>
      intro a m L st ha hm hb hL hkv
      obtain ⟨s1, sl, sv, bh, k⟩ := st
      obtain ⟨j, hj1, hj2, rfl⟩ := hkv
      have h0 : L[0]? = some (den1 a) := hL 0 (by omega)
      cases L with
      | nil => simp at h0
      | cons den L' =>
        have hden : den = den1 a := by simpa using h0
        subst hden
        subst hm
        have hz : a + 0 = a := Nat.add_zero a
        have hpos : 0 < d * a := Nat.mul_pos (by omega : 0 < d) (by omega : 0 < a)
        have hb0 : d * a ≤ XX := by have := hb 0 (by omega); rwa [hz] at this
        have hb' : ∀ i, i < f → d * (a + 1 + i) ≤ XX := by
          intro i hi
          have := hb (i + 1) (by omega)
          rw [show a + (i + 1) = a + 1 + i by omega] at this
          exact this
        have hL' : ∀ i, i < f → L'[i]? = some (den1 (a + 1 + i)) := by
          intro i hi
          have := hL (i + 1) (by omega)
          rw [List.getElem?_cons_succ] at this
          rw [show a + (i + 1) = a + 1 + i by omega] at this
          exact this
        simp only [innerC, innerG]
        by_cases heq : XX / (d * a) = XX / j
        · rw [if_pos heq, if_pos heq,
            ih (a + 1) (d * a + d) L'
              (s1 + SH * sgc ps a / den1 a, sl, sv, bh + cdiv (SH * sgc ps a) (den1 a), XX / j)
              (by omega) (by ring) hb' hL' ⟨j, hj1, hj2, rfl⟩]
        · rw [if_neg heq, if_neg heq, hg j hj1 hj2,
            ih (a + 1) (d * a + d) L'
              (s1 + SH * sgc ps a / den1 a, sl + bh * (g (XX / j)).1,
                sv + bh * (g (XX / j)).2, cdiv (SH * sgc ps a) (den1 a), XX / (d * a))
              (by omega) (by ring) hb' hL' ⟨d * a, Nat.succ_le_of_lt hpos, hb0, rfl⟩]

theorem termC_eq {tv : Tr (ℕ × ℕ)} {g : ℕ → ℕ × ℕ} {dl : List ℕ}
    (hg : ∀ n, 1 ≤ n → n ≤ XX → tv.get (1, 0) (XX / n) = g (XX / n))
    (hL : ∀ i, i < XX → dl[i]? = some (den1 (i + 1)))
    (d : ℕ) (hd : 1 ≤ d) (hdX : d ≤ XX) : termC tv dl d = termG g d := by
  have hle : d * (XX / d) ≤ XX := by
    rw [Nat.mul_comm]
    exact Nat.div_mul_le_self XX d
  have hq : XX / d ≤ XX := Nat.div_le_self XX d
  have hf : ∀ i, i < XX / d → d * (1 + i) ≤ XX := by
    intro i hi
    exact Nat.le_trans (Nat.mul_le_mul_left d (by omega : 1 + i ≤ XX / d)) hle
  have hL2 : ∀ i, i < XX / d → dl[i]? = some (den1 (1 + i)) := by
    intro i hi
    rw [hL i (by omega), show i + 1 = 1 + i by omega]
  have hv1 : tv.get (1, 0) 1 = g 1 := by
    show tv.get (1, 0) (XX / XX) = g (XX / XX)
    exact hg XX (by decide) (by decide)
  simp only [termC, termG]
  by_cases hp : (oddPrimes d).prod = d
  · rw [if_pos hp, if_pos hp,
      innerC_eq hg d (oddPrimes d) hd hdX (XX / d) 1 d dl (0, 0, 0, 0, XX / d)
        (by omega) (by rw [Nat.mul_one]) hf hL2 ⟨d, hd, hdX, rfl⟩,
      hv1]
  · rw [if_neg hp, if_neg hp]

theorem outerC_eq_transfer {tv : Tr (ℕ × ℕ)} {g : ℕ → ℕ × ℕ} {dl : List ℕ}
    (hg : ∀ n, 1 ≤ n → n ≤ XX → tv.get (1, 0) (XX / n) = g (XX / n))
    (hL : ∀ i, i < XX → dl[i]? = some (den1 (i + 1))) :
    ∀ n, n ≤ 5000 → outerC tv dl n = outerG g n := by
  intro n
  induction n with
  | zero => intro _; rfl
  | succ n ih =>
      intro hn
      have hx : XX = 10000 := rfl
      have h1 : 2 * n + 1 ≤ XX := by omega
      rw [outerC, outerG, ih (by omega), termC_eq hg hL (2 * n + 1) (by omega) h1]

theorem hdL : ∀ i, i < XX → (sV.dl.reverse)[i]? = some (den1 (i + 1)) := by
  intro i hi
  have h := sV_spec.2.2.2.2.2
  rw [min_eq_right (by decide : XX ≤ KK - 1)] at h
  rw [h, List.reverse_reverse, List.getElem?_map]
  simp [hi]

end OuterCGadget

/-- The same table read through the balanced decision tree `gT`. -/
theorem hmap : keysLit.map OuterCGadget.gT = valsLit := by decide +kernel

theorem hMap : keysLit.map (fun k => sV.tv.get (1, 0) k) = keysLit.map OuterCGadget.gT :=
  hTab.trans hmap.symm

theorem hmem1 : ∀ n ∈ Finset.Icc 1 100, XX / n ∈ keysLit := by decide +kernel

theorem hmem2 : ∀ n ∈ Finset.Icc 101 XX, XX / n ∈ keysLit := by decide +kernel

theorem forall_eq_of_map_eq {α β : Type} {l : List α} {f g : α → β} (h : l.map f = l.map g) :
    ∀ a ∈ l, f a = g a := by
  induction l with
  | nil => intro a ha; cases ha
  | cons x xs ih =>
    rw [List.map_cons, List.map_cons] at h
    simp only [List.cons.injEq] at h
    obtain ⟨h1, h2⟩ := h
    intro a ha
    simp only [List.mem_cons] at ha
    rcases ha with rfl | ha
    · exact h1
    · exact ih h2 a ha

/-- Every quotient $\lfloor 10^4/n\rfloor$ that the inner sums query is a grid point. -/
theorem hg : ∀ n, 1 ≤ n → n ≤ XX → sV.tv.get (1, 0) (XX / n) = OuterCGadget.gT (XX / n) := by
  intro n hn1 hn2
  have hmem : XX / n ∈ keysLit := by
    rcases Nat.lt_or_ge n 101 with hn | hn
    · exact hmem1 n (Finset.mem_Icc.mpr ⟨hn1, by omega⟩)
    · exact hmem2 n (Finset.mem_Icc.mpr ⟨hn, hn2⟩)
  exact forall_eq_of_map_eq hMap (XX / n) hmem

theorem solution : (Finset.range 2500).sum (fun k => termC sV.tv sV.dl.reverse (2 * (2500 + k) + 1)) = 2012127206316125214966091937521708336479998416249328313895635 := by
  have hx : XX = 10000 := rfl
  rw [Finset.sum_congr rfl (fun k hk =>
        OuterCGadget.termC_eq hg OuterCGadget.hdL (2 * (2500 + k) + 1) (by omega)
        (by have hkr : k < 2500 := Finset.mem_range.mp hk; omega))]
  decide +kernel
